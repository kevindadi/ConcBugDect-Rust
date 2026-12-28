//! Pluggable UniPN temporal model-checking trait implementations for `pn-check`.
//!
//! - [`EvalContext`] implements [`unipn::AtomEvaluator<AtomPred>`], exposing both
//!   state predicates (`eval_state`) and state-event edge predicates (`eval_step`).
//! - [`PnCtlChecker`] implements [`unipn::CtlChecker<G>`] for any [`unipn::BidirStateGraph`]
//!   (including [`pn_engine::CsrStateGraph`] and [`unipn::ReachabilityGraph`]) with full
//!   Fair-CTL support (`Justice` + `Compassion` via iterative Tarjan fair-SCC decomposition
//!   and trigger pruning), truncation-aware sink stuttering, vacuity detection, and
//!   shortest finite / verified fair-lasso counterexamples.
//! - [`PnLtlChecker`] implements [`unipn::LtlChecker<G>`] for any [`unipn::StateGraph`]
//!   with State-Event Fair-LTL (`eval_step`), GPWV Generalized Büchi Automaton construction,
//!   edge-level Compassion SCC pruning, and fair accepting lasso reconstruction.

use std::collections::{BTreeSet, VecDeque};

use fixedbitset::FixedBitSet;
use pn_ir::TransId;
use rustc_hash::{FxHashMap, FxHashSet};
use unipn::{
    ActionTransition, AtomEvaluator, BidirStateGraph, CtlChecker, CtlFormula as UnipnCtl,
    FairnessConstraint as UnipnFairness, LassoTrace, LtlChecker, LtlFormula as UnipnLtl,
    StateGraph, TemporalCheckResult, TemporalError,
};

use crate::ast::AtomPred;
use crate::eval_ctx::EvalContext;

impl AtomEvaluator<AtomPred> for EvalContext<'_> {
    fn eval_state(&self, state: usize, atom: &AtomPred) -> bool {
        u32::try_from(state).is_ok_and(|s| self.eval_state_atom_single(atom, s))
    }

    fn eval_step(&self, from: usize, edge_tag: usize, _to: usize, atom: &AtomPred) -> bool {
        let Ok(s) = u32::try_from(from) else {
            return false;
        };
        let Ok(t) = u32::try_from(edge_tag) else {
            return false;
        };
        self.eval_atom_at_step(atom, s, Some(TransId(t)))
    }

    fn format_atom(&self, atom: &AtomPred) -> String {
        format!("{atom:?}")
    }
}

// ──────────────────── Fair-CTL Checker (`PnCtlChecker`) ────────────────────

/// Fair-CTL model checker implementing UniPN's [`CtlChecker`] over any
/// [`BidirStateGraph`] (including [`pn_engine::CsrStateGraph`]).
///
/// Unlike UniPN's [`unipn::BuiltinCtlChecker`], [`PnCtlChecker`] supports both
/// weak (`Justice`) and strong (`Compassion`) state-propositional fairness
/// constraints directly over bidirectional state graphs.
#[derive(Debug, Clone, Copy, Default)]
pub struct PnCtlChecker;

enum CtlFairSpec {
    Justice(FixedBitSet),
    Compassion {
        trigger: FixedBitSet,
        response: FixedBitSet,
    },
}

struct FairSccResult {
    fair_seeds: FixedBitSet,
    fair_sccs: Vec<Vec<usize>>,
}

impl<G: BidirStateGraph> CtlChecker<G> for PnCtlChecker
where
    G::Action: ActionTransition,
{
    fn check_ctl<A, E: AtomEvaluator<A>>(
        &self,
        graph: &G,
        formula: &UnipnCtl<A>,
        fairness: &[UnipnFairness<A>],
        eval: &E,
    ) -> Result<TemporalCheckResult, TemporalError> {
        let n = graph.state_count();
        if n == 0 {
            return Ok(TemporalCheckResult {
                satisfied: true,
                vacuous: false,
                vacuous_antecedents: Vec::new(),
                trace: None,
            });
        }

        let fair_specs: Vec<CtlFairSpec> = fairness
            .iter()
            .map(|fc| match fc {
                UnipnFairness::Justice { atom } => CtlFairSpec::Justice(eval_atom_set(n, atom, eval)),
                UnipnFairness::Compassion { enabled, taken } => CtlFairSpec::Compassion {
                    trigger: eval_atom_set(n, enabled, eval),
                    response: eval_atom_set(n, taken, eval),
                },
            })
            .collect();

        let sat = eval_ctl_rec(graph, formula, &fair_specs, eval);
        let init = graph.initial_state();
        let satisfied = init < n && sat.contains(init);

        let mut vacuous_antecedents = Vec::new();
        collect_vacuous_antecedents(graph, formula, &fair_specs, eval, &mut vacuous_antecedents);
        let vacuous = !vacuous_antecedents.is_empty();

        let trace = if !satisfied {
            build_ctl_cex(graph, formula, &fair_specs, eval)
        } else {
            None
        };

        Ok(TemporalCheckResult {
            satisfied,
            vacuous,
            vacuous_antecedents,
            trace,
        })
    }
}

fn all_states(n: usize) -> FixedBitSet {
    let mut bs = FixedBitSet::with_capacity(n);
    bs.insert_range(..);
    bs
}

fn eval_atom_set<A, E: AtomEvaluator<A>>(n: usize, atom: &A, eval: &E) -> FixedBitSet {
    let mut bs = FixedBitSet::with_capacity(n);
    for s in 0..n {
        if eval.eval_state(s, atom) {
            bs.insert(s);
        }
    }
    bs
}

fn is_stuttering_sink<G: StateGraph>(graph: &G, s: usize) -> bool {
    if graph.is_truncated_frontier(s) {
        return false;
    }
    let mut has_out = false;
    graph.for_each_out_edge(s, |_, _| has_out = true);
    !has_out
}

fn pre_exists<G: BidirStateGraph>(graph: &G, target: &FixedBitSet) -> FixedBitSet {
    let n = graph.state_count();
    let mut pre = FixedBitSet::with_capacity(n);
    for t in target.ones() {
        if is_stuttering_sink(graph, t) {
            pre.insert(t);
        }
        graph.for_each_in_edge(t, |pred, _| {
            if pred < n {
                pre.insert(pred);
            }
        });
    }
    pre
}

fn eval_eu<G: BidirStateGraph>(
    graph: &G,
    phi: &FixedBitSet,
    psi: &FixedBitSet,
) -> FixedBitSet {
    let n = graph.state_count();
    let mut sat = psi.clone();
    let mut q: VecDeque<usize> = psi.ones().collect();
    while let Some(v) = q.pop_front() {
        graph.for_each_in_edge(v, |pred, _| {
            if pred < n && phi.contains(pred) && !sat.contains(pred) {
                sat.insert(pred);
                q.push_back(pred);
            }
        });
    }
    sat
}

fn tarjan_induced<G: StateGraph>(graph: &G, active: &FixedBitSet) -> Vec<Vec<usize>> {
    let n = graph.state_count();
    let mut index = vec![u32::MAX; n];
    let mut lowlink = vec![u32::MAX; n];
    let mut on_stack = FixedBitSet::with_capacity(n);
    let mut stack: Vec<usize> = Vec::new();
    let mut next_idx = 0u32;
    let mut sccs = Vec::new();

    struct Frame {
        v: usize,
        pos: usize,
        edges: Vec<usize>,
    }

    let collect_edges = |v: usize| -> Vec<usize> {
        let mut out = Vec::new();
        graph.for_each_out_edge(v, |dst, _| {
            if dst < n && active.contains(dst) {
                out.push(dst);
            }
        });
        out
    };

    for start in active.ones() {
        if index[start] != u32::MAX {
            continue;
        }
        index[start] = next_idx;
        lowlink[start] = next_idx;
        next_idx += 1;
        stack.push(start);
        on_stack.insert(start);
        let mut call_stack = vec![Frame {
            v: start,
            pos: 0,
            edges: collect_edges(start),
        }];

        while let Some(frame) = call_stack.last_mut() {
            if frame.pos < frame.edges.len() {
                let w = frame.edges[frame.pos];
                frame.pos += 1;
                if index[w] == u32::MAX {
                    index[w] = next_idx;
                    lowlink[w] = next_idx;
                    next_idx += 1;
                    stack.push(w);
                    on_stack.insert(w);
                    call_stack.push(Frame {
                        v: w,
                        pos: 0,
                        edges: collect_edges(w),
                    });
                } else if on_stack.contains(w) {
                    lowlink[frame.v] = lowlink[frame.v].min(index[w]);
                }
            } else {
                let v = frame.v;
                call_stack.pop();
                if let Some(parent) = call_stack.last() {
                    lowlink[parent.v] = lowlink[parent.v].min(lowlink[v]);
                }
                if lowlink[v] == index[v] {
                    let mut comp = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack.set(w, false);
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    sccs.push(comp);
                }
            }
        }
    }
    sccs
}

fn compute_fair_sccs<G: StateGraph>(
    graph: &G,
    phi: &FixedBitSet,
    fair: &[CtlFairSpec],
) -> FairSccResult {
    let n = graph.state_count();
    if n == 0 || phi.count_ones(..) == 0 {
        return FairSccResult {
            fair_seeds: FixedBitSet::with_capacity(n),
            fair_sccs: Vec::new(),
        };
    }

    let mut active = phi.clone();
    loop {
        let sccs = tarjan_induced(graph, &active);
        let mut fair_seeds = FixedBitSet::with_capacity(n);
        let mut fair_sccs = Vec::new();
        let mut removed_for_compassion = false;

        for scc in sccs {
            let is_nontrivial = if scc.len() > 1 {
                true
            } else {
                let s = scc[0];
                let mut has_self_loop = false;
                let mut has_out = false;
                graph.for_each_out_edge(s, |dst, _| {
                    has_out = true;
                    if dst == s {
                        has_self_loop = true;
                    }
                });
                has_self_loop || (!has_out && !graph.is_truncated_frontier(s))
            };
            if !is_nontrivial {
                continue;
            }

            let ok_justice = fair.iter().all(|f| match f {
                CtlFairSpec::Justice(jset) => scc.iter().any(|&s| jset.contains(s)),
                CtlFairSpec::Compassion { .. } => true,
            });
            if !ok_justice {
                continue;
            }

            let mut failed_compassion = false;
            for f in fair {
                if let CtlFairSpec::Compassion { trigger, response } = f {
                    let hits_trig = scc.iter().any(|&s| trigger.contains(s));
                    let hits_resp = scc.iter().any(|&s| response.contains(s));
                    if hits_trig && !hits_resp {
                        for &s in &scc {
                            if trigger.contains(s) {
                                active.set(s, false);
                            }
                        }
                        failed_compassion = true;
                        removed_for_compassion = true;
                    }
                }
            }
            if failed_compassion {
                continue;
            }

            for &s in &scc {
                fair_seeds.insert(s);
            }
            fair_sccs.push(scc);
        }

        if !removed_for_compassion {
            return FairSccResult {
                fair_seeds,
                fair_sccs,
            };
        }
    }
}

fn eval_eg_fair<G: BidirStateGraph>(
    graph: &G,
    phi: &FixedBitSet,
    fair: &[CtlFairSpec],
) -> FixedBitSet {
    let n = graph.state_count();
    if n == 0 || phi.count_ones(..) == 0 {
        return FixedBitSet::with_capacity(n);
    }
    let info = compute_fair_sccs(graph, phi, fair);
    eval_eu(graph, phi, &info.fair_seeds)
}

fn eval_ctl_rec<G: BidirStateGraph, A, E: AtomEvaluator<A>>(
    graph: &G,
    formula: &UnipnCtl<A>,
    fair: &[CtlFairSpec],
    eval: &E,
) -> FixedBitSet {
    let n = graph.state_count();
    match formula {
        UnipnCtl::True => all_states(n),
        UnipnCtl::False => FixedBitSet::with_capacity(n),
        UnipnCtl::Atom { atom } => eval_atom_set(n, atom, eval),
        UnipnCtl::Not { arg } => {
            let mut bs = eval_ctl_rec(graph, arg, fair, eval);
            bs.toggle_range(..);
            bs
        }
        UnipnCtl::And { args } => {
            let mut acc = all_states(n);
            for arg in args {
                let s = eval_ctl_rec(graph, arg, fair, eval);
                acc.intersect_with(&s);
            }
            acc
        }
        UnipnCtl::Or { args } => {
            let mut acc = FixedBitSet::with_capacity(n);
            for arg in args {
                let s = eval_ctl_rec(graph, arg, fair, eval);
                acc.union_with(&s);
            }
            acc
        }
        UnipnCtl::Implies { lhs, rhs } => {
            let mut sa = eval_ctl_rec(graph, lhs, fair, eval);
            sa.toggle_range(..);
            let sb = eval_ctl_rec(graph, rhs, fair, eval);
            sa.union_with(&sb);
            sa
        }
        UnipnCtl::Ex { arg } => {
            let mut phi_sat = eval_ctl_rec(graph, arg, fair, eval);
            if !fair.is_empty() {
                let fair_states = eval_eg_fair(graph, &all_states(n), fair);
                phi_sat.intersect_with(&fair_states);
            }
            pre_exists(graph, &phi_sat)
        }
        UnipnCtl::Ax { arg } => {
            let mut not_phi = eval_ctl_rec(graph, arg, fair, eval);
            not_phi.toggle_range(..);
            if !fair.is_empty() {
                let fair_states = eval_eg_fair(graph, &all_states(n), fair);
                not_phi.intersect_with(&fair_states);
            }
            let mut ex = pre_exists(graph, &not_phi);
            ex.toggle_range(..);
            ex
        }
        UnipnCtl::Ef { arg } => {
            let mut target = eval_ctl_rec(graph, arg, fair, eval);
            if !fair.is_empty() {
                let fair_states = eval_eg_fair(graph, &all_states(n), fair);
                target.intersect_with(&fair_states);
            }
            eval_eu(graph, &all_states(n), &target)
        }
        UnipnCtl::Eg { arg } => {
            let phi_sat = eval_ctl_rec(graph, arg, fair, eval);
            eval_eg_fair(graph, &phi_sat, fair)
        }
        UnipnCtl::Ag { arg } => {
            let mut not_phi = eval_ctl_rec(graph, arg, fair, eval);
            not_phi.toggle_range(..);
            if !fair.is_empty() {
                let fair_states = eval_eg_fair(graph, &all_states(n), fair);
                not_phi.intersect_with(&fair_states);
            }
            let mut ef = eval_eu(graph, &all_states(n), &not_phi);
            ef.toggle_range(..);
            ef
        }
        UnipnCtl::Af { arg } => {
            let mut not_phi = eval_ctl_rec(graph, arg, fair, eval);
            not_phi.toggle_range(..);
            let mut eg = eval_eg_fair(graph, &not_phi, fair);
            eg.toggle_range(..);
            eg
        }
        UnipnCtl::Eu { lhs, rhs } => {
            let phi_sat = eval_ctl_rec(graph, lhs, fair, eval);
            let mut psi_sat = eval_ctl_rec(graph, rhs, fair, eval);
            if !fair.is_empty() {
                let fair_states = eval_eg_fair(graph, &all_states(n), fair);
                psi_sat.intersect_with(&fair_states);
            }
            eval_eu(graph, &phi_sat, &psi_sat)
        }
        UnipnCtl::Au { lhs, rhs } => {
            let phi_sat = eval_ctl_rec(graph, lhs, fair, eval);
            let psi_sat = eval_ctl_rec(graph, rhs, fair, eval);
            let mut not_psi = psi_sat;
            not_psi.toggle_range(..);
            let mut both_false = phi_sat;
            both_false.toggle_range(..);
            both_false.intersect_with(&not_psi);
            if !fair.is_empty() {
                let fair_states = eval_eg_fair(graph, &all_states(n), fair);
                both_false.intersect_with(&fair_states);
            }
            let eu = eval_eu(graph, &not_psi, &both_false);
            let eg = eval_eg_fair(graph, &not_psi, fair);
            let mut bad = eu;
            bad.union_with(&eg);
            bad.toggle_range(..);
            bad
        }
    }
}

fn format_ctl_brief<A, E: AtomEvaluator<A>>(f: &UnipnCtl<A>, eval: &E) -> String {
    match f {
        UnipnCtl::True => "true".to_string(),
        UnipnCtl::False => "false".to_string(),
        UnipnCtl::Atom { atom } => eval.format_atom(atom),
        UnipnCtl::Not { arg } => format!("!({})", format_ctl_brief(arg, eval)),
        _ => "formula".to_string(),
    }
}

fn collect_vacuous_antecedents<G: BidirStateGraph, A, E: AtomEvaluator<A>>(
    graph: &G,
    formula: &UnipnCtl<A>,
    fair: &[CtlFairSpec],
    eval: &E,
    out: &mut Vec<String>,
) {
    match formula {
        UnipnCtl::Ag { arg } => {
            if let UnipnCtl::Implies { lhs, .. } = &**arg {
                let sat = eval_ctl_rec(graph, lhs, fair, eval);
                if sat.count_ones(..) == 0 {
                    out.push(format_ctl_brief(lhs, eval));
                }
            }
        }
        UnipnCtl::Implies { lhs, .. } => {
            let sat = eval_ctl_rec(graph, lhs, fair, eval);
            if !sat.contains(graph.initial_state()) {
                out.push(format_ctl_brief(lhs, eval));
            }
        }
        _ => {}
    }
}

fn bfs_restricted_path<G: StateGraph>(
    graph: &G,
    start: usize,
    allowed: Option<&FixedBitSet>,
    targets: &FixedBitSet,
) -> Option<(Vec<usize>, Vec<usize>)>
where
    G::Action: ActionTransition,
{
    let n = graph.state_count();
    if targets.contains(start) {
        return Some((vec![start], Vec::new()));
    }
    let mut visited = FixedBitSet::with_capacity(n);
    let mut parent: Vec<Option<(usize, usize)>> = vec![None; n];
    let mut q = VecDeque::new();
    visited.insert(start);
    q.push_back(start);

    let mut found = None;
    'outer: while let Some(u) = q.pop_front() {
        let mut nexts = Vec::new();
        graph.for_each_out_edge(u, |v, act| {
            nexts.push((v, act.transition_id().index()));
        });
        for (v, edge_idx) in nexts {
            if v >= n || visited.contains(v) {
                continue;
            }
            if !targets.contains(v) && allowed.is_some_and(|a| !a.contains(v)) {
                continue;
            }
            visited.insert(v);
            parent[v] = Some((u, edge_idx));
            if targets.contains(v) {
                found = Some(v);
                break 'outer;
            }
            q.push_back(v);
        }
    }

    let mut cur = found?;
    let mut rev_states = vec![cur];
    let mut rev_edges = Vec::new();
    while cur != start {
        let (p, e) = parent[cur]?;
        rev_edges.push(e);
        rev_states.push(p);
        cur = p;
    }
    rev_states.reverse();
    rev_edges.reverse();
    Some((rev_states, rev_edges))
}

fn build_fair_lasso_in_scc<G: StateGraph>(
    graph: &G,
    scc: &[usize],
    entry: usize,
    fair: &[CtlFairSpec],
) -> (Vec<usize>, Vec<usize>)
where
    G::Action: ActionTransition,
{
    let n = graph.state_count();
    let mut in_scc = FixedBitSet::with_capacity(n);
    for &s in scc {
        in_scc.insert(s);
    }

    if scc.len() == 1 {
        let mut self_edge = None;
        graph.for_each_out_edge(entry, |dst, act| {
            if dst == entry && self_edge.is_none() {
                self_edge = Some(act.transition_id().index());
            }
        });
        return match self_edge {
            Some(e) => (vec![entry], vec![e]),
            None => (vec![entry], Vec::new()),
        };
    }

    // Collect required witness sets inside the SCC: every Justice set + every triggered
    // Compassion response set.
    let mut required_sets: Vec<&FixedBitSet> = Vec::new();
    for f in fair {
        match f {
            CtlFairSpec::Justice(jset) => required_sets.push(jset),
            CtlFairSpec::Compassion { trigger, response } => {
                if scc.iter().any(|&s| trigger.contains(s)) {
                    required_sets.push(response);
                }
            }
        }
    }

    let mut cycle_states = Vec::new();
    let mut cycle_edges = Vec::new();
    let mut cur = entry;

    for req in required_sets {
        if cycle_states.iter().any(|&s| req.contains(s)) || req.contains(cur) {
            continue;
        }
        let mut scc_targets = req.clone();
        scc_targets.intersect_with(&in_scc);
        if let Some((seg_states, seg_edges)) =
            bfs_restricted_path(graph, cur, Some(&in_scc), &scc_targets)
        {
            for (&s, &e) in seg_states.iter().zip(seg_edges.iter()) {
                cycle_states.push(s);
                cycle_edges.push(e);
            }
            cur = *seg_states.last().unwrap_or(&cur);
        }
    }

    // Close the cycle back to `entry` with at least one real edge.
    let mut visited = FixedBitSet::with_capacity(n);
    let mut parent: Vec<Option<(usize, usize)>> = vec![None; n];
    let mut q = VecDeque::new();
    let mut first_edges = Vec::new();
    graph.for_each_out_edge(cur, |v, act| {
        if v < n && in_scc.contains(v) {
            first_edges.push((v, act.transition_id().index()));
        }
    });

    let mut close_edge = None;
    for (v, e) in first_edges {
        if v == entry {
            close_edge = Some((vec![cur], vec![e]));
            break;
        }
        if !visited.contains(v) {
            visited.insert(v);
            parent[v] = Some((cur, e));
            q.push_back(v);
        }
    }

    if close_edge.is_none() {
        'bfs: while let Some(u) = q.pop_front() {
            let mut nexts = Vec::new();
            graph.for_each_out_edge(u, |v, act| {
                if v < n && in_scc.contains(v) {
                    nexts.push((v, act.transition_id().index()));
                }
            });
            for (v, e) in nexts {
                if v == entry {
                    let mut rev_s = vec![u];
                    let mut rev_e = vec![e];
                    let mut back = u;
                    while back != cur {
                        let Some((p, pe)) = parent[back] else {
                            break;
                        };
                        rev_e.push(pe);
                        rev_s.push(p);
                        back = p;
                    }
                    rev_s.reverse();
                    rev_e.reverse();
                    close_edge = Some((rev_s, rev_e));
                    break 'bfs;
                }
                if !visited.contains(v) {
                    visited.insert(v);
                    parent[v] = Some((u, e));
                    q.push_back(v);
                }
            }
        }
    }

    if let Some((seg_s, seg_e)) = close_edge {
        cycle_states.extend(seg_s);
        cycle_edges.extend(seg_e);
    } else if cycle_states.is_empty() {
        cycle_states.push(entry);
    }

    (cycle_states, cycle_edges)
}

fn build_eg_lasso<G: StateGraph>(
    graph: &G,
    init: usize,
    phi: &FixedBitSet,
    fair: &[CtlFairSpec],
) -> Option<LassoTrace>
where
    G::Action: ActionTransition,
{
    if !phi.contains(init) {
        return None;
    }
    let info = compute_fair_sccs(graph, phi, fair);
    let (prefix_states, prefix_edges) =
        bfs_restricted_path(graph, init, Some(phi), &info.fair_seeds)?;
    let entry = *prefix_states.last()?;
    let scc = info.fair_sccs.iter().find(|c| c.contains(&entry))?;
    let (cycle_states, cycle_edges) = build_fair_lasso_in_scc(graph, scc, entry, fair);
    Some(LassoTrace {
        prefix_states,
        prefix_edges,
        cycle_states,
        cycle_edges,
    })
}

fn build_ctl_cex<G: BidirStateGraph, A, E: AtomEvaluator<A>>(
    graph: &G,
    formula: &UnipnCtl<A>,
    fair: &[CtlFairSpec],
    eval: &E,
) -> Option<LassoTrace>
where
    G::Action: ActionTransition,
{
    let n = graph.state_count();
    let init = graph.initial_state();
    match formula {
        UnipnCtl::Ag { arg } => {
            let mut bad = eval_ctl_rec(graph, arg, fair, eval);
            bad.toggle_range(..);
            if !fair.is_empty() {
                let fair_states = eval_eg_fair(graph, &all_states(n), fair);
                bad.intersect_with(&fair_states);
            }
            let (prefix_states, prefix_edges) = bfs_restricted_path(graph, init, None, &bad)?;
            Some(LassoTrace {
                prefix_states,
                prefix_edges,
                cycle_states: Vec::new(),
                cycle_edges: Vec::new(),
            })
        }
        UnipnCtl::Af { arg } => {
            let mut not_phi = eval_ctl_rec(graph, arg, fair, eval);
            not_phi.toggle_range(..);
            build_eg_lasso(graph, init, &not_phi, fair)
        }
        UnipnCtl::Ax { arg } => {
            let mut not_phi = eval_ctl_rec(graph, arg, fair, eval);
            not_phi.toggle_range(..);
            if !fair.is_empty() {
                let fair_states = eval_eg_fair(graph, &all_states(n), fair);
                not_phi.intersect_with(&fair_states);
            }
            let mut found = None;
            graph.for_each_out_edge(init, |dst, act| {
                if found.is_none() && dst < n && not_phi.contains(dst) {
                    found = Some((dst, act.transition_id().index()));
                }
            });
            if let Some((dst, e)) = found {
                return Some(LassoTrace {
                    prefix_states: vec![init, dst],
                    prefix_edges: vec![e],
                    cycle_states: Vec::new(),
                    cycle_edges: Vec::new(),
                });
            }
            if is_stuttering_sink(graph, init) && not_phi.contains(init) {
                return Some(LassoTrace {
                    prefix_states: vec![init],
                    prefix_edges: Vec::new(),
                    cycle_states: vec![init],
                    cycle_edges: Vec::new(),
                });
            }
            None
        }
        UnipnCtl::Au { lhs, rhs } => {
            let phi_sat = eval_ctl_rec(graph, lhs, fair, eval);
            let mut not_psi = eval_ctl_rec(graph, rhs, fair, eval);
            not_psi.toggle_range(..);
            let mut both_false = phi_sat;
            both_false.toggle_range(..);
            both_false.intersect_with(&not_psi);
            if !fair.is_empty() {
                let fair_states = eval_eg_fair(graph, &all_states(n), fair);
                both_false.intersect_with(&fair_states);
            }
            let eu = eval_eu(graph, &not_psi, &both_false);
            if eu.contains(init) {
                let (prefix_states, prefix_edges) =
                    bfs_restricted_path(graph, init, Some(&not_psi), &both_false)?;
                return Some(LassoTrace {
                    prefix_states,
                    prefix_edges,
                    cycle_states: Vec::new(),
                    cycle_edges: Vec::new(),
                });
            }
            build_eg_lasso(graph, init, &not_psi, fair)
        }
        _ => Some(LassoTrace {
            prefix_states: vec![init],
            prefix_edges: Vec::new(),
            cycle_states: Vec::new(),
            cycle_edges: Vec::new(),
        }),
    }
}

// ──────────────────── State-Event Fair-LTL Checker (`PnLtlChecker`) ────────────────────

/// State-Event Fair-LTL model checker implementing UniPN's [`LtlChecker`] over
/// any [`StateGraph`] (including [`pn_engine::CsrStateGraph`]).
///
/// Evaluates atomic propositions on every step via [`AtomEvaluator::eval_step`]
/// (falling back to [`AtomEvaluator::eval_state`] on non-truncated sink stutter
/// loops), builds a GPWV Generalized Büchi Automaton, applies edge-level
/// Compassion SCC pruning, and reconstructs fair accepting lassos.
#[derive(Debug, Clone, Copy, Default)]
pub struct PnLtlChecker;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum IndexedNnf {
    True,
    False,
    Pos(usize),
    Neg(usize),
    And(Box<IndexedNnf>, Box<IndexedNnf>),
    Or(Box<IndexedNnf>, Box<IndexedNnf>),
    X(Box<IndexedNnf>),
    U(Box<IndexedNnf>, Box<IndexedNnf>),
    R(Box<IndexedNnf>, Box<IndexedNnf>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum IndexedLit {
    Pos(usize),
    Neg(usize),
}

#[derive(Debug, Clone)]
struct IndexedGbaEdge {
    to: usize,
    literals: Vec<IndexedLit>,
    acc_mask: u64,
}

struct IndexedGba {
    num_states: usize,
    initials: Vec<usize>,
    edges_from: Vec<Vec<IndexedGbaEdge>>,
    num_until_sets: usize,
}

#[derive(Debug, Clone, Copy)]
struct ProdEdge {
    to: usize,
    edge_tag: Option<usize>,
    acc_mask: u64,
    trig_mask: u64,
    resp_mask: u64,
    active: bool,
}

fn push_atom<'a, A>(atoms: &mut Vec<&'a A>, atom: &'a A) -> usize {
    let idx = atoms.len();
    atoms.push(atom);
    idx
}

fn ltl_to_nnf<'a, A>(f: &'a UnipnLtl<A>, negated: bool, atoms: &mut Vec<&'a A>) -> IndexedNnf {
    if !negated {
        match f {
            UnipnLtl::True => IndexedNnf::True,
            UnipnLtl::False => IndexedNnf::False,
            UnipnLtl::Atom { atom } => IndexedNnf::Pos(push_atom(atoms, atom)),
            UnipnLtl::Not { arg } => ltl_to_nnf(arg, true, atoms),
            UnipnLtl::And { args } => {
                let mut iter = args.iter().map(|a| ltl_to_nnf(a, false, atoms));
                match iter.next() {
                    None => IndexedNnf::True,
                    Some(first) => iter.fold(first, |acc, x| {
                        IndexedNnf::And(Box::new(acc), Box::new(x))
                    }),
                }
            }
            UnipnLtl::Or { args } => {
                let mut iter = args.iter().map(|a| ltl_to_nnf(a, false, atoms));
                match iter.next() {
                    None => IndexedNnf::False,
                    Some(first) => iter.fold(first, |acc, x| {
                        IndexedNnf::Or(Box::new(acc), Box::new(x))
                    }),
                }
            }
            UnipnLtl::Implies { lhs, rhs } => IndexedNnf::Or(
                Box::new(ltl_to_nnf(lhs, true, atoms)),
                Box::new(ltl_to_nnf(rhs, false, atoms)),
            ),
            UnipnLtl::Next { arg } => IndexedNnf::X(Box::new(ltl_to_nnf(arg, false, atoms))),
            UnipnLtl::Eventually { arg } => {
                IndexedNnf::U(Box::new(IndexedNnf::True), Box::new(ltl_to_nnf(arg, false, atoms)))
            }
            UnipnLtl::Always { arg } => {
                IndexedNnf::R(Box::new(IndexedNnf::False), Box::new(ltl_to_nnf(arg, false, atoms)))
            }
            UnipnLtl::Until { lhs, rhs } => IndexedNnf::U(
                Box::new(ltl_to_nnf(lhs, false, atoms)),
                Box::new(ltl_to_nnf(rhs, false, atoms)),
            ),
            UnipnLtl::Release { lhs, rhs } => IndexedNnf::R(
                Box::new(ltl_to_nnf(lhs, false, atoms)),
                Box::new(ltl_to_nnf(rhs, false, atoms)),
            ),
        }
    } else {
        match f {
            UnipnLtl::True => IndexedNnf::False,
            UnipnLtl::False => IndexedNnf::True,
            UnipnLtl::Atom { atom } => IndexedNnf::Neg(push_atom(atoms, atom)),
            UnipnLtl::Not { arg } => ltl_to_nnf(arg, false, atoms),
            UnipnLtl::And { args } => {
                let mut iter = args.iter().map(|a| ltl_to_nnf(a, true, atoms));
                match iter.next() {
                    None => IndexedNnf::False,
                    Some(first) => iter.fold(first, |acc, x| {
                        IndexedNnf::Or(Box::new(acc), Box::new(x))
                    }),
                }
            }
            UnipnLtl::Or { args } => {
                let mut iter = args.iter().map(|a| ltl_to_nnf(a, true, atoms));
                match iter.next() {
                    None => IndexedNnf::True,
                    Some(first) => iter.fold(first, |acc, x| {
                        IndexedNnf::And(Box::new(acc), Box::new(x))
                    }),
                }
            }
            UnipnLtl::Implies { lhs, rhs } => IndexedNnf::And(
                Box::new(ltl_to_nnf(lhs, false, atoms)),
                Box::new(ltl_to_nnf(rhs, true, atoms)),
            ),
            UnipnLtl::Next { arg } => IndexedNnf::X(Box::new(ltl_to_nnf(arg, true, atoms))),
            UnipnLtl::Eventually { arg } => {
                IndexedNnf::R(Box::new(IndexedNnf::False), Box::new(ltl_to_nnf(arg, true, atoms)))
            }
            UnipnLtl::Always { arg } => {
                IndexedNnf::U(Box::new(IndexedNnf::True), Box::new(ltl_to_nnf(arg, true, atoms)))
            }
            UnipnLtl::Until { lhs, rhs } => IndexedNnf::R(
                Box::new(ltl_to_nnf(lhs, true, atoms)),
                Box::new(ltl_to_nnf(rhs, true, atoms)),
            ),
            UnipnLtl::Release { lhs, rhs } => IndexedNnf::U(
                Box::new(ltl_to_nnf(lhs, true, atoms)),
                Box::new(ltl_to_nnf(rhs, true, atoms)),
            ),
        }
    }
}

fn collect_indexed_untils(nnf: &IndexedNnf, out: &mut Vec<IndexedNnf>) {
    match nnf {
        IndexedNnf::U(a, b) => {
            if !out.contains(nnf) {
                out.push(nnf.clone());
            }
            collect_indexed_untils(a, out);
            collect_indexed_untils(b, out);
        }
        IndexedNnf::R(a, b) | IndexedNnf::And(a, b) | IndexedNnf::Or(a, b) => {
            collect_indexed_untils(a, out);
            collect_indexed_untils(b, out);
        }
        IndexedNnf::X(x) => collect_indexed_untils(x, out),
        _ => {}
    }
}

fn satisfies_indexed_trivial(
    now: &BTreeSet<IndexedLit>,
    old: &BTreeSet<IndexedNnf>,
    f: &IndexedNnf,
) -> bool {
    match f {
        IndexedNnf::True => true,
        IndexedNnf::False => false,
        IndexedNnf::Pos(i) => now.contains(&IndexedLit::Pos(*i)),
        IndexedNnf::Neg(i) => now.contains(&IndexedLit::Neg(*i)),
        IndexedNnf::And(a, b) => {
            satisfies_indexed_trivial(now, old, a) && satisfies_indexed_trivial(now, old, b)
        }
        IndexedNnf::Or(a, b) => {
            satisfies_indexed_trivial(now, old, a) || satisfies_indexed_trivial(now, old, b)
        }
        _ => old.contains(f),
    }
}

fn build_indexed_gba(nnf: &IndexedNnf) -> Result<IndexedGba, TemporalError> {
    const MAX_GBA_STATES: usize = 512;
    let mut untils = Vec::new();
    collect_indexed_untils(nnf, &mut untils);
    if untils.len() > 48 {
        return Err(TemporalError::ResourceLimit {
            detail: "LTL formula exceeds 48 U/F obligations".to_string(),
        });
    }

    #[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
    struct TableauNode {
        incoming: Vec<usize>,
        now: BTreeSet<IndexedLit>,
        old: BTreeSet<IndexedNnf>,
        next: BTreeSet<IndexedNnf>,
    }

    fn expand(
        mut new: Vec<IndexedNnf>,
        mut old: BTreeSet<IndexedNnf>,
        mut next: BTreeSet<IndexedNnf>,
        mut lits: BTreeSet<IndexedLit>,
        incoming_from: usize,
        nodes: &mut Vec<TableauNode>,
        limit: usize,
    ) -> Result<(), TemporalError> {
        if nodes.len() > limit {
            return Err(TemporalError::ResourceLimit {
                detail: format!("LTL GBA exceeded {limit} tableau states"),
            });
        }
        while let Some(f) = new.pop() {
            match f {
                IndexedNnf::True => {}
                IndexedNnf::False => return Ok(()),
                IndexedNnf::Pos(i) => {
                    if lits.contains(&IndexedLit::Neg(i)) {
                        return Ok(());
                    }
                    lits.insert(IndexedLit::Pos(i));
                }
                IndexedNnf::Neg(i) => {
                    if lits.contains(&IndexedLit::Pos(i)) {
                        return Ok(());
                    }
                    lits.insert(IndexedLit::Neg(i));
                }
                IndexedNnf::And(a, b) => {
                    new.push(*a);
                    new.push(*b);
                }
                IndexedNnf::Or(a, b) => {
                    old.insert(IndexedNnf::Or(a.clone(), b.clone()));
                    let mut n1 = new.clone();
                    n1.push(*a);
                    expand(
                        n1,
                        old.clone(),
                        next.clone(),
                        lits.clone(),
                        incoming_from,
                        nodes,
                        limit,
                    )?;
                    let mut n2 = new;
                    n2.push(*b);
                    expand(n2, old, next, lits, incoming_from, nodes, limit)?;
                    return Ok(());
                }
                IndexedNnf::X(x) => {
                    old.insert(IndexedNnf::X(x.clone()));
                    next.insert(*x);
                }
                IndexedNnf::U(a, b) => {
                    let orig = IndexedNnf::U(a.clone(), b.clone());
                    old.insert(orig.clone());
                    let mut n1 = new.clone();
                    n1.push(*a);
                    let mut nx1 = next.clone();
                    nx1.insert(orig);
                    expand(
                        n1,
                        old.clone(),
                        nx1,
                        lits.clone(),
                        incoming_from,
                        nodes,
                        limit,
                    )?;
                    let mut n2 = new;
                    n2.push(*b);
                    expand(n2, old, next, lits, incoming_from, nodes, limit)?;
                    return Ok(());
                }
                IndexedNnf::R(a, b) => {
                    let orig = IndexedNnf::R(a.clone(), b.clone());
                    old.insert(orig.clone());
                    let mut n1 = new.clone();
                    n1.push(*b.clone());
                    let mut nx1 = next.clone();
                    nx1.insert(orig);
                    expand(
                        n1,
                        old.clone(),
                        nx1,
                        lits.clone(),
                        incoming_from,
                        nodes,
                        limit,
                    )?;
                    let mut n2 = new;
                    n2.push(*a);
                    n2.push(*b);
                    expand(n2, old, next, lits, incoming_from, nodes, limit)?;
                    return Ok(());
                }
            }
        }

        if let Some(existing) = nodes
            .iter_mut()
            .find(|n| n.now == lits && n.old == old && n.next == next)
        {
            if !existing.incoming.contains(&incoming_from) {
                existing.incoming.push(incoming_from);
            }
        } else {
            let new_idx = nodes.len();
            let next_list: Vec<IndexedNnf> = next.iter().cloned().collect();
            nodes.push(TableauNode {
                incoming: vec![incoming_from],
                now: lits,
                old,
                next,
            });
            expand(
                next_list,
                BTreeSet::new(),
                BTreeSet::new(),
                BTreeSet::new(),
                new_idx + 1,
                nodes,
                limit,
            )?;
        }
        Ok(())
    }

    let mut nodes = Vec::new();
    expand(
        vec![nnf.clone()],
        BTreeSet::new(),
        BTreeSet::new(),
        BTreeSet::new(),
        0,
        &mut nodes,
        MAX_GBA_STATES,
    )?;

    let count = nodes.len();
    let mut initials = Vec::new();
    let mut raw_succs = vec![Vec::new(); count];
    for (to_idx, node) in nodes.iter().enumerate() {
        for &src_tag in &node.incoming {
            if src_tag == 0 {
                initials.push(to_idx);
            } else {
                raw_succs[src_tag - 1].push(to_idx);
            }
        }
    }

    let mut edges_from = vec![Vec::new(); count];
    for (from_idx, node) in nodes.iter().enumerate() {
        let mut acc_mask = 0u64;
        for (ui, uform) in untils.iter().enumerate() {
            if !node.old.contains(uform) {
                acc_mask |= 1u64 << ui;
            } else if let IndexedNnf::U(_, b) = uform
                && satisfies_indexed_trivial(&node.now, &node.old, b)
            {
                acc_mask |= 1u64 << ui;
            }
        }
        let literals: Vec<IndexedLit> = node.now.iter().copied().collect();
        for &to in &raw_succs[from_idx] {
            edges_from[from_idx].push(IndexedGbaEdge {
                to,
                literals: literals.clone(),
                acc_mask,
            });
        }
    }

    Ok(IndexedGba {
        num_states: count,
        initials,
        edges_from,
        num_until_sets: untils.len(),
    })
}

fn eval_atom_step<A, E: AtomEvaluator<A>>(
    eval: &E,
    atom: &A,
    from: usize,
    step: Option<(usize, usize)>,
) -> bool {
    match step {
        Some((edge_tag, to)) => eval.eval_step(from, edge_tag, to, atom),
        None => eval.eval_state(from, atom),
    }
}

fn tarjan_prod(
    active: &FxHashSet<usize>,
    adj: &FxHashMap<usize, Vec<ProdEdge>>,
) -> Vec<Vec<usize>> {
    let mut index_map: FxHashMap<usize, u32> = FxHashMap::default();
    let mut low_map: FxHashMap<usize, u32> = FxHashMap::default();
    let mut on_stack: FxHashSet<usize> = FxHashSet::default();
    let mut stack: Vec<usize> = Vec::new();
    let mut next_idx = 0u32;
    let mut sccs = Vec::new();

    struct Frame {
        v: usize,
        pos: usize,
        succs: Vec<usize>,
    }

    let mut ordered: Vec<usize> = active.iter().copied().collect();
    ordered.sort_unstable();

    for start in ordered {
        if index_map.contains_key(&start) {
            continue;
        }
        index_map.insert(start, next_idx);
        low_map.insert(start, next_idx);
        next_idx += 1;
        stack.push(start);
        on_stack.insert(start);
        let succs = adj
            .get(&start)
            .map(|es| {
                es.iter()
                    .filter(|e| e.active && active.contains(&e.to))
                    .map(|e| e.to)
                    .collect()
            })
            .unwrap_or_default();
        let mut call_stack = vec![Frame {
            v: start,
            pos: 0,
            succs,
        }];

        while let Some(frame) = call_stack.last_mut() {
            if frame.pos < frame.succs.len() {
                let w = frame.succs[frame.pos];
                frame.pos += 1;
                if !index_map.contains_key(&w) {
                    index_map.insert(w, next_idx);
                    low_map.insert(w, next_idx);
                    next_idx += 1;
                    stack.push(w);
                    on_stack.insert(w);
                    let ws = adj
                        .get(&w)
                        .map(|es| {
                            es.iter()
                                .filter(|e| e.active && active.contains(&e.to))
                                .map(|e| e.to)
                                .collect()
                        })
                        .unwrap_or_default();
                    call_stack.push(Frame {
                        v: w,
                        pos: 0,
                        succs: ws,
                    });
                } else if on_stack.contains(&w) {
                    let wi = index_map[&w];
                    let vl = low_map.get_mut(&frame.v).unwrap();
                    if wi < *vl {
                        *vl = wi;
                    }
                }
            } else {
                let v = frame.v;
                call_stack.pop();
                let vl = low_map[&v];
                if let Some(parent) = call_stack.last() {
                    let pl = low_map.get_mut(&parent.v).unwrap();
                    if vl < *pl {
                        *pl = vl;
                    }
                }
                if vl == index_map[&v] {
                    let mut comp = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack.remove(&w);
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    sccs.push(comp);
                }
            }
        }
    }
    sccs
}

fn reconstruct_prod_lasso(
    scc: &[usize],
    initials: &[usize],
    parent: &FxHashMap<usize, (usize, Option<usize>)>,
    adj: &FxHashMap<usize, Vec<ProdEdge>>,
    gba_count: usize,
    required_acc_mask: u64,
) -> LassoTrace {
    let scc_set: FxHashSet<usize> = scc.iter().copied().collect();
    let init_set: FxHashSet<usize> = initials.iter().copied().collect();

    // Pick shortest-prefix entry node in `scc`.
    let mut best_entry = scc[0];
    let mut best_prefix: Vec<(usize, Option<usize>)> = Vec::new();
    let mut best_len = usize::MAX;
    for &cand in scc {
        let mut chain = Vec::new();
        let mut cur = cand;
        let mut ok = true;
        while !init_set.contains(&cur) {
            let Some(&(p, e)) = parent.get(&cur) else {
                ok = false;
                break;
            };
            chain.push((p, e));
            cur = p;
        }
        if ok && chain.len() < best_len {
            best_len = chain.len();
            best_entry = cand;
            chain.reverse();
            best_prefix = chain;
        }
    }

    let mut prefix_states: Vec<usize> = best_prefix.iter().map(|&(p, _)| p / gba_count).collect();
    prefix_states.push(best_entry / gba_count);
    let prefix_edges: Vec<usize> = best_prefix.iter().filter_map(|&(_, e)| e).collect();

    // Build closed accepting cycle inside `scc` visiting every required acceptance bit.
    let mut missing = required_acc_mask;
    let mut cur = best_entry;
    let mut raw_cycle: Vec<(usize, Option<usize>)> = Vec::new();

    // Helper BFS inside `scc` from `start` to an edge satisfying `pred`.
    let find_edge_path = |start: usize, pred: &dyn Fn(&ProdEdge) -> bool| {
        let mut visited: FxHashSet<usize> = FxHashSet::default();
        let mut par: FxHashMap<usize, (usize, Option<usize>)> = FxHashMap::default();
        let mut q = VecDeque::new();
        visited.insert(start);
        q.push_back(start);
        while let Some(u) = q.pop_front() {
            if let Some(edges) = adj.get(&u) {
                for e in edges {
                    if !e.active || !scc_set.contains(&e.to) {
                        continue;
                    }
                    if pred(e) {
                        let mut seg = vec![(u, e.edge_tag)];
                        let mut back = u;
                        while back != start {
                            let &(p, pe) = par.get(&back).unwrap();
                            seg.push((p, pe));
                            back = p;
                        }
                        seg.reverse();
                        return Some((seg, e.to, e.acc_mask));
                    }
                    if visited.insert(e.to) {
                        par.insert(e.to, (u, e.edge_tag));
                        q.push_back(e.to);
                    }
                }
            }
        }
        None
    };

    while missing != 0 {
        let target_bit = 1u64 << missing.trailing_zeros();
        let Some((seg, next_node, mask)) =
            find_edge_path(cur, &|e: &ProdEdge| (e.acc_mask & target_bit) != 0)
        else {
            break;
        };
        raw_cycle.extend(seg);
        cur = next_node;
        missing &= !mask;
    }

    // Close cycle back to `best_entry` (requiring at least one step if `raw_cycle` is empty).
    if raw_cycle.is_empty() || cur != best_entry {
        if let Some((seg, _, _)) = find_edge_path(cur, &|e: &ProdEdge| e.to == best_entry) {
            raw_cycle.extend(seg);
        }
    }

    // Pure sink stutter cycle (`edge_tag == None` for all steps) -> UniPN convention:
    // `cycle_states == [sink]`, `cycle_edges == []`.
    if raw_cycle.iter().all(|&(_, e)| e.is_none()) {
        return LassoTrace {
            prefix_states,
            prefix_edges,
            cycle_states: vec![best_entry / gba_count],
            cycle_edges: Vec::new(),
        };
    }

    let mut cycle_states = Vec::with_capacity(raw_cycle.len());
    let mut cycle_edges = Vec::with_capacity(raw_cycle.len());
    for (pnode, opt_e) in raw_cycle {
        if let Some(e) = opt_e {
            cycle_states.push(pnode / gba_count);
            cycle_edges.push(e);
        }
    }

    LassoTrace {
        prefix_states,
        prefix_edges,
        cycle_states,
        cycle_edges,
    }
}

impl<G: StateGraph> LtlChecker<G> for PnLtlChecker
where
    G::Action: ActionTransition,
{
    fn check_ltl<A, E: AtomEvaluator<A>>(
        &self,
        graph: &G,
        formula: &UnipnLtl<A>,
        fairness: &[UnipnFairness<A>],
        eval: &E,
    ) -> Result<TemporalCheckResult, TemporalError> {
        let n = graph.state_count();
        if n == 0 {
            return Ok(TemporalCheckResult {
                satisfied: true,
                vacuous: false,
                vacuous_antecedents: Vec::new(),
                trace: None,
            });
        }

        let mut atoms: Vec<&A> = Vec::new();
        let neg_nnf = ltl_to_nnf(formula, true, &mut atoms);
        let gba = build_indexed_gba(&neg_nnf)?;

        let mut justice_atoms: Vec<&A> = Vec::new();
        let mut compassion_atoms: Vec<(&A, &A)> = Vec::new();
        for fc in fairness {
            match fc {
                UnipnFairness::Justice { atom } => justice_atoms.push(atom),
                UnipnFairness::Compassion { enabled, taken } => {
                    compassion_atoms.push((enabled, taken));
                }
            }
        }

        let total_acc_bits = gba.num_until_sets + justice_atoms.len();
        if total_acc_bits > 64 {
            return Err(TemporalError::ResourceLimit {
                detail: format!(
                    "LTL verification requires {total_acc_bits} acceptance bits (> 64)"
                ),
            });
        }
        if compassion_atoms.len() > 64 {
            return Err(TemporalError::ResourceLimit {
                detail: format!(
                    "LTL verification has {} compassion constraints (> 64)",
                    compassion_atoms.len()
                ),
            });
        }

        let gba_count = gba.num_states;
        if gba_count == 0 {
            return Ok(TemporalCheckResult {
                satisfied: true,
                vacuous: false,
                vacuous_antecedents: Vec::new(),
                trace: None,
            });
        }

        let prod_id = |s: usize, q: usize| -> usize { s * gba_count + q };
        let mut adj: FxHashMap<usize, Vec<ProdEdge>> = FxHashMap::default();
        let mut parent: FxHashMap<usize, (usize, Option<usize>)> = FxHashMap::default();
        let mut initials = Vec::new();
        let mut bfs = VecDeque::new();
        let mut visited = FxHashSet::default();

        let init = graph.initial_state();
        for &iq in &gba.initials {
            let p = prod_id(init, iq);
            if visited.insert(p) {
                initials.push(p);
                bfs.push_back(p);
            }
        }

        while let Some(pid) = bfs.pop_front() {
            let s = pid / gba_count;
            let q = pid % gba_count;

            let mut model_steps: Vec<(usize, Option<usize>)> = Vec::new();
            graph.for_each_out_edge(s, |dst, act| {
                model_steps.push((dst, Some(act.transition_id().index())));
            });
            if model_steps.is_empty() && !graph.is_truncated_frontier(s) {
                model_steps.push((s, None));
            }

            let mut out_list = Vec::new();
            for (d, opt_edge) in model_steps {
                let step = opt_edge.map(|e| (e, d));
                for edge in &gba.edges_from[q] {
                    let ok = edge.literals.iter().all(|lit| match *lit {
                        IndexedLit::Pos(i) => eval_atom_step(eval, atoms[i], s, step),
                        IndexedLit::Neg(i) => !eval_atom_step(eval, atoms[i], s, step),
                    });
                    if !ok {
                        continue;
                    }
                    let next_pid = prod_id(d, edge.to);
                    let mut acc_mask = edge.acc_mask;
                    for (ji, &ja) in justice_atoms.iter().enumerate() {
                        if eval_atom_step(eval, ja, s, step) {
                            acc_mask |= 1u64 << (gba.num_until_sets + ji);
                        }
                    }
                    let mut trig_mask = 0u64;
                    let mut resp_mask = 0u64;
                    for (ci, &(en, tk)) in compassion_atoms.iter().enumerate() {
                        if eval_atom_step(eval, en, s, step) {
                            trig_mask |= 1u64 << ci;
                        }
                        if eval_atom_step(eval, tk, s, step) {
                            resp_mask |= 1u64 << ci;
                        }
                    }
                    out_list.push(ProdEdge {
                        to: next_pid,
                        edge_tag: opt_edge,
                        acc_mask,
                        trig_mask,
                        resp_mask,
                        active: true,
                    });
                    if visited.insert(next_pid) {
                        parent.insert(next_pid, (pid, opt_edge));
                        bfs.push_back(next_pid);
                    }
                }
            }
            adj.insert(pid, out_list);
        }

        let required_acc_mask = if total_acc_bits == 0 {
            0
        } else {
            u64::MAX >> (64 - total_acc_bits)
        };

        let active_nodes: FxHashSet<usize> = visited.iter().copied().collect();
        let accepting_scc = loop {
            let sccs = tarjan_prod(&active_nodes, &adj);
            let mut found = None;
            let mut pruned = false;

            for scc in sccs {
                let scc_set: FxHashSet<usize> = scc.iter().copied().collect();
                let mut has_edge = false;
                let mut acc_union = 0u64;
                let mut trig_union = 0u64;
                let mut resp_union = 0u64;

                for &u in &scc {
                    if let Some(edges) = adj.get(&u) {
                        for e in edges {
                            if e.active && scc_set.contains(&e.to) {
                                has_edge = true;
                                acc_union |= e.acc_mask;
                                trig_union |= e.trig_mask;
                                resp_union |= e.resp_mask;
                            }
                        }
                    }
                }
                if !has_edge || (acc_union & required_acc_mask) != required_acc_mask {
                    continue;
                }
                let missing_resp = trig_union & !resp_union;
                if missing_resp != 0 {
                    for &u in &scc {
                        if let Some(edges) = adj.get_mut(&u) {
                            for e in edges.iter_mut() {
                                if e.active
                                    && scc_set.contains(&e.to)
                                    && (e.trig_mask & missing_resp) != 0
                                {
                                    e.active = false;
                                    pruned = true;
                                }
                            }
                        }
                    }
                    continue;
                }
                found = Some(scc);
                break;
            }

            if found.is_some() || !pruned {
                break found;
            }
        };

        let Some(scc) = accepting_scc else {
            return Ok(TemporalCheckResult {
                satisfied: true,
                vacuous: false,
                vacuous_antecedents: Vec::new(),
                trace: None,
            });
        };

        let trace = reconstruct_prod_lasso(
            &scc,
            &initials,
            &parent,
            &adj,
            gba_count,
            required_acc_mask,
        );
        Ok(TemporalCheckResult {
            satisfied: false,
            vacuous: false,
            vacuous_antecedents: Vec::new(),
            trace: Some(trace),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use pn_engine::{CompiledNetSystem, ExploreConfig, PnEngineExplorer};
    use pn_ir::{
        DiagnosticDb, ExecUnitKind, NetBuilder, PlaceRoleKind, ResourceKind, SemanticAction,
        SourceAnchorId,
    };
    use unipn::{BuiltinCtlChecker, FnAtomEvaluator, StateExplorer};

    #[test]
    fn pn_ctl_and_ltl_checkers_implement_unipn_traits_over_csr_graph() {
        // Two-state loop s0 <-> s1 with an exit s0 -> s2 (terminal):
        // Under no fairness, AF(at s2) fails (lasso s0 -> s1 -> s0);
        // under Justice(at s2) or Compassion(at s0 -> at s2), AF(at s2) and F(at s2) hold!
        let mut db = DiagnosticDb::new();
        let fn_sym = db.intern("demo::spin");
        let u0 = db.add_exec_unit(
            ExecUnitKind::MainThread,
            "main".into(),
            fn_sym,
            SourceAnchorId::NONE,
        );
        let r0 = db.add_resource(
            "flag".into(),
            None,
            ResourceKind::SyncMutex,
            SourceAnchorId::NONE,
            1,
            1,
        );

        let mut nb = NetBuilder::new();
        let p0 = nb.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p1 = nb.add_place("p1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_end = nb.add_place("end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);

        let t_go = nb.add_transition(
            "go".into(),
            Some(u0),
            SemanticAction::AcquireEnter {
                unit: u0,
                res: r0,
                is_write: true,
            },
            SourceAnchorId::NONE,
        );
        nb.add_input(p0, t_go, 1);
        nb.add_output(t_go, p1, 1);

        let t_back = nb.add_transition(
            "back".into(),
            Some(u0),
            SemanticAction::Release {
                unit: u0,
                res: r0,
                is_write: true,
                is_cleanup: false,
            },
            SourceAnchorId::NONE,
        );
        nb.add_input(p1, t_back, 1);
        nb.add_output(t_back, p0, 1);

        let t_exit = nb.add_transition(
            "exit".into(),
            Some(u0),
            SemanticAction::FuncReturn { unit: u0 },
            SourceAnchorId::NONE,
        );
        nb.add_input(p0, t_exit, 1);
        nb.add_output(t_exit, p_end, 1);

        let net = nb.build();
        let sys = CompiledNetSystem::new(&net);
        let explorer = PnEngineExplorer::new(ExploreConfig::default(), Vec::new());
        let graph = explorer.explore(&sys, sys.initial_state()).unwrap();

        let eval = EvalContext::new(&net, &db, &graph);

        // 1. Fair-CTL: BuiltinCtlChecker rejects fairness, whereas PnCtlChecker evaluates it!
        let af_done = UnipnCtl::Af {
            arg: Box::new(UnipnCtl::Atom {
                atom: AtomPred::AllFinished,
            }),
        };
        let justice = vec![UnipnFairness::Justice {
            atom: AtomPred::AllFinished,
        }];
        assert!(matches!(
            BuiltinCtlChecker.check_ctl(&graph, &af_done, &justice, &eval),
            Err(TemporalError::UnsupportedFairness { .. })
        ));

        let unfair_ctl = PnCtlChecker
            .check_ctl(&graph, &af_done, &[], &eval)
            .expect("unfair CTL");
        assert!(!unfair_ctl.satisfied);
        assert!(
            unfair_ctl
                .trace
                .as_ref()
                .is_some_and(|t| !t.cycle_states.is_empty()),
            "unfair AF violation must produce a lasso trace"
        );

        let fair_ctl = PnCtlChecker
            .check_ctl(&graph, &af_done, &justice, &eval)
            .expect("fair CTL");
        assert!(fair_ctl.satisfied);

        // 2. State-Event Fair-LTL using `AtomPred::Fired` (edge predicate evaluated via `eval_step`).
        let f_exit = UnipnLtl::Eventually {
            arg: Box::new(UnipnLtl::Atom {
                atom: AtomPred::Fired(crate::ast::TransFilter::TransId(t_exit.0)),
            }),
        };
        let unfair_ltl = PnLtlChecker
            .check_ltl(&graph, &f_exit, &[], &eval)
            .expect("unfair SE-LTL");
        assert!(!unfair_ltl.satisfied);

        let comp = vec![UnipnFairness::Compassion {
            enabled: AtomPred::Enabled(crate::ast::TransFilter::TransId(t_exit.0)),
            taken: AtomPred::Fired(crate::ast::TransFilter::TransId(t_exit.0)),
        }];
        let fair_ltl = PnLtlChecker
            .check_ltl(&graph, &f_exit, &comp, &eval)
            .expect("fair SE-LTL with compassion");
        assert!(fair_ltl.satisfied);

        // 3. Also works with arbitrary closure evaluators (`FnAtomEvaluator`).
        let end_p = p_end;
        let layout = graph.layout.clone();
        let fn_eval = FnAtomEvaluator::new(
            |s, &want_done: &bool| {
                let is_done = graph.state(s).is_some_and(|m| m.tokens(&layout, end_p) > 0);
                is_done == want_done
            },
            |&w: &bool| if w { "done".into() } else { "!done".into() },
        );
        let ef_done = UnipnCtl::Ef {
            arg: Box::new(UnipnCtl::Atom { atom: true }),
        };
        assert!(
            PnCtlChecker
                .check_ctl(&graph, &ef_done, &[], &fn_eval)
                .unwrap()
                .satisfied
        );
    }
}
