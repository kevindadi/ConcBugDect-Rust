//! Branching-time Computation Tree Logic (CTL) and Fair-CTL model checker.
//!
//! # Semantics & Algorithms
//! Evaluates CTL formulas (`EX`, `AX`, `EF`, `AF`, `EG`, `AG`, `E[phi U psi]`, `A[phi U psi]`)
//! over a finite [`crate::engine::CsrStateGraph`] with optional state-propositional weak fairness
//! (Justice `GF(p)`) and strong fairness (Compassion `GF(trigger) -> GF(response)`):
//! - Non-truncated sink states (`out_degree(s) == 0 && !is_truncated_frontier(s)`) are given
//!   an implicit stuttering self-loop so infinite-path quantifiers remain consistent with
//!   SE-LTL ([`crate::check::ltl`]).
//! - `EG_fair(phi)` computes verified fair SCCs via iterative Tarjan decomposition +
//!   Compassion trigger pruning (`compute_fair_sccs`), followed by backward reachability
//!   `E[phi U fair_seeds]` so valid prefixes through pruned trigger states are preserved.
//! - Defensive fairness validation in [`resolve_fairness_state_sets`] and [`try_check_ctl`]
//!   rejects edge predicates (`fired`/`stepped`) and temporal/past operators inside CTL
//!   fairness rather than collapsing them to empty sets.
//! - Counterexample synthesis builds true shortest paths for `AG`/`AX`/`AU` (finite) and
//!   verified fair lassos visiting every Justice set (and triggered Compassion response)
//!   inside a fair SCC for `AF`/`AU` (infinite).

use std::collections::VecDeque;

use fixedbitset::FixedBitSet;
use crate::ir::TransId;

use crate::check::ast::{AtomPred, CtlFormula, FairnessConstraint, TraceStep, WitnessTrace};
use crate::check::eval_ctx::EvalContext;

/// Result of CTL / Fair-CTL verification over a finite state graph.
#[derive(Debug, Clone)]
pub struct CtlCheckResult {
    /// Whether the formula holds at `graph.initial`.
    pub holds: bool,
    /// States where the formula holds (`sat_states[s]` is true iff `s |= formula`).
    pub sat_states: FixedBitSet,
    /// Optional witness (when checking `EF` / `EG` that holds) or counterexample
    /// (when checking `AG` / `AF` / `AX` / `AU` that fails).
    pub witness: Option<WitnessTrace>,
    /// Vacuity warning: e.g. checking `AG(p -> AF q)` where `p` never held anywhere.
    pub vacuous: bool,
}

/// Evaluates a CTL formula with optional weak/strong state fairness constraints, returning
/// `Err` if any fairness constraint uses unsupported edge predicates (`fired`/`stepped`) or
/// temporal/past operators.
pub fn try_check_ctl(
    ctx: &EvalContext<'_>,
    formula: &CtlFormula,
    fairness: &[FairnessConstraint],
) -> Result<CtlCheckResult, String> {
    let fair_sets = resolve_fairness_state_sets(ctx, fairness)?;
    Ok(check_ctl_with_fair_specs(ctx, formula, &fair_sets))
}

/// Evaluates a CTL formula with optional weak/strong fairness constraints over `EvalContext`.
/// Uses `FixedBitSet` fixpoint iteration and iterative Tarjan SCC for `EG` / `EG_fair`.
///
/// Any invalid edge/temporal fairness constraint passed programmatically is skipped with a
/// warning rather than silently collapsing to an always-false `Justice(empty)` set; callers
/// wanting a strict `Result` should use [`try_check_ctl`].
pub fn check_ctl(
    ctx: &EvalContext<'_>,
    formula: &CtlFormula,
    fairness: &[FairnessConstraint],
) -> CtlCheckResult {
    let mut fair_sets = Vec::with_capacity(fairness.len());
    for fc in fairness {
        match resolve_single_fairness(ctx, fc) {
            Ok(spec) => fair_sets.push(spec),
            Err(msg) => {
                log::warn!("Ignoring unsupported CTL fairness constraint: {msg}");
            }
        }
    }
    check_ctl_with_fair_specs(ctx, formula, &fair_sets)
}

fn check_ctl_with_fair_specs(
    ctx: &EvalContext<'_>,
    formula: &CtlFormula,
    fair_sets: &[FairSpec],
) -> CtlCheckResult {
    let sat_states = eval_ctl_rec(ctx, formula, fair_sets);
    let init = ctx.graph.initial as usize;
    let holds = init < ctx.num_states && sat_states.contains(init);

    let vacuous = check_implication_vacuity(ctx, formula, fair_sets);

    let witness = if !holds {
        build_counterexample(ctx, formula, &sat_states, fair_sets)
    } else {
        None
    };

    CtlCheckResult {
        holds,
        sat_states,
        witness,
        vacuous,
    }
}

enum FairSpec {
    Justice(FixedBitSet),
    Compassion {
        trigger: FixedBitSet,
        response: FixedBitSet,
    },
}

fn resolve_single_fairness(
    ctx: &EvalContext<'_>,
    fc: &FairnessConstraint,
) -> Result<FairSpec, String> {
    match fc {
        FairnessConstraint::Justice(ltl) => {
            let ctl = ltl_to_state_pred(ltl)?;
            Ok(FairSpec::Justice(eval_ctl_rec(ctx, &ctl, &[])))
        }
        FairnessConstraint::Compassion { trigger, response } => {
            let t = ltl_to_state_pred(trigger)?;
            let r = ltl_to_state_pred(response)?;
            Ok(FairSpec::Compassion {
                trigger: eval_ctl_rec(ctx, &t, &[]),
                response: eval_ctl_rec(ctx, &r, &[]),
            })
        }
    }
}

fn resolve_fairness_state_sets(
    ctx: &EvalContext<'_>,
    fairness: &[FairnessConstraint],
) -> Result<Vec<FairSpec>, String> {
    fairness
        .iter()
        .map(|fc| resolve_single_fairness(ctx, fc))
        .collect()
}

fn ltl_to_state_pred(ltl: &crate::check::ast::LtlFormula) -> Result<CtlFormula, String> {
    use crate::check::ast::LtlFormula;
    match ltl {
        LtlFormula::Atom(AtomPred::Fired(_) | AtomPred::Stepped(_)) => Err(
            "edge predicates fired(...)/stepped(...) are not supported in CTL fairness; use LTL:"
                .to_string(),
        ),
        LtlFormula::Atom(a) => Ok(CtlFormula::Atom(a.clone())),
        LtlFormula::Not(x) => Ok(CtlFormula::Not(Box::new(ltl_to_state_pred(x)?))),
        LtlFormula::And(a, b) => Ok(CtlFormula::And(
            Box::new(ltl_to_state_pred(a)?),
            Box::new(ltl_to_state_pred(b)?),
        )),
        LtlFormula::Or(a, b) => Ok(CtlFormula::Or(
            Box::new(ltl_to_state_pred(a)?),
            Box::new(ltl_to_state_pred(b)?),
        )),
        LtlFormula::Implies(a, b) => Ok(CtlFormula::Implies(
            Box::new(ltl_to_state_pred(a)?),
            Box::new(ltl_to_state_pred(b)?),
        )),
        _ => Err(
            "temporal or past operators are not supported in CTL fairness; use state propositions only"
                .to_string(),
        ),
    }
}

fn eval_ctl_rec(ctx: &EvalContext<'_>, formula: &CtlFormula, fair: &[FairSpec]) -> FixedBitSet {
    let n = ctx.num_states;
    match formula {
        CtlFormula::Atom(atom) => ctx.eval_state_atom(atom),
        CtlFormula::Not(inner) => {
            let mut bs = eval_ctl_rec(ctx, inner, fair);
            bs.toggle_range(..);
            bs
        }
        CtlFormula::And(a, b) => {
            let mut sa = eval_ctl_rec(ctx, a, fair);
            let sb = eval_ctl_rec(ctx, b, fair);
            sa.intersect_with(&sb);
            sa
        }
        CtlFormula::Or(a, b) => {
            let mut sa = eval_ctl_rec(ctx, a, fair);
            let sb = eval_ctl_rec(ctx, b, fair);
            sa.union_with(&sb);
            sa
        }
        CtlFormula::Implies(a, b) => {
            let mut sa = eval_ctl_rec(ctx, a, fair);
            sa.toggle_range(..);
            let sb = eval_ctl_rec(ctx, b, fair);
            sa.union_with(&sb);
            sa
        }
        CtlFormula::EX(phi) => {
            // If fairness is active, restrict EX to fair states (states lying on >=1 fair path).
            let mut phi_sat = eval_ctl_rec(ctx, phi, fair);
            if !fair.is_empty() {
                let fair_states = eval_eg_fair(ctx, &all_states(n), fair);
                phi_sat.intersect_with(&fair_states);
            }
            pre_exists(ctx, &phi_sat)
        }
        CtlFormula::AX(phi) => {
            // AX phi = !EX(!phi)
            let mut not_phi = eval_ctl_rec(ctx, phi, fair);
            not_phi.toggle_range(..);
            if !fair.is_empty() {
                let fair_states = eval_eg_fair(ctx, &all_states(n), fair);
                not_phi.intersect_with(&fair_states);
            }
            let mut ex = pre_exists(ctx, &not_phi);
            ex.toggle_range(..);
            ex
        }
        CtlFormula::EF(phi) => {
            let target = if fair.is_empty() {
                eval_ctl_rec(ctx, phi, fair)
            } else {
                let mut t = eval_ctl_rec(ctx, phi, fair);
                let fair_states = eval_eg_fair(ctx, &all_states(n), fair);
                t.intersect_with(&fair_states);
                t
            };
            eval_eu(ctx, &all_states(n), &target)
        }
        CtlFormula::EG(phi) => {
            let phi_sat = eval_ctl_rec(ctx, phi, fair);
            eval_eg_fair(ctx, &phi_sat, fair)
        }
        CtlFormula::AG(phi) => {
            // AG phi = !EF(!phi)
            let mut not_phi = eval_ctl_rec(ctx, phi, fair);
            not_phi.toggle_range(..);
            let ef = if fair.is_empty() {
                eval_eu(ctx, &all_states(n), &not_phi)
            } else {
                let fair_states = eval_eg_fair(ctx, &all_states(n), fair);
                not_phi.intersect_with(&fair_states);
                eval_eu(ctx, &all_states(n), &not_phi)
            };
            let mut out = ef;
            out.toggle_range(..);
            out
        }
        CtlFormula::AF(phi) => {
            // AF phi = !EG(!phi)
            let mut not_phi = eval_ctl_rec(ctx, phi, fair);
            not_phi.toggle_range(..);
            let mut eg = eval_eg_fair(ctx, &not_phi, fair);
            eg.toggle_range(..);
            eg
        }
        CtlFormula::EU(phi, psi) => {
            let phi_sat = eval_ctl_rec(ctx, phi, fair);
            let mut psi_sat = eval_ctl_rec(ctx, psi, fair);
            if !fair.is_empty() {
                let fair_states = eval_eg_fair(ctx, &all_states(n), fair);
                psi_sat.intersect_with(&fair_states);
            }
            eval_eu(ctx, &phi_sat, &psi_sat)
        }
        CtlFormula::AU(phi, psi) => {
            // A[phi U psi] = !(E[!psi U (!phi & !psi)] | EG(!psi))
            let phi_sat = eval_ctl_rec(ctx, phi, fair);
            let psi_sat = eval_ctl_rec(ctx, psi, fair);
            let mut not_psi = psi_sat.clone();
            not_psi.toggle_range(..);
            let mut not_phi = phi_sat;
            not_phi.toggle_range(..);
            let mut both_false = not_phi;
            both_false.intersect_with(&not_psi);
            if !fair.is_empty() {
                let fair_states = eval_eg_fair(ctx, &all_states(n), fair);
                both_false.intersect_with(&fair_states);
            }
            let eu = eval_eu(ctx, &not_psi, &both_false);
            let eg = eval_eg_fair(ctx, &not_psi, fair);
            let mut bad = eu;
            bad.union_with(&eg);
            bad.toggle_range(..);
            bad
        }
    }
}

fn all_states(n: usize) -> FixedBitSet {
    let mut bs = FixedBitSet::with_capacity(n);
    bs.insert_range(..);
    bs
}

/// Existential pre-image: states `s` with at least one successor in `target`.
/// Note: blocked terminal states (`out_degree == 0`) are treated as having an implicit
/// self-loop in standard Petri-net CTL/LTL semantics so infinite-path operators remain sound.
fn pre_exists(ctx: &EvalContext<'_>, target: &FixedBitSet) -> FixedBitSet {
    let n = ctx.num_states;
    let mut pre = FixedBitSet::with_capacity(n);
    for t in target.ones() {
        let tu = t as u32;
        if ctx.graph.out_degree(tu) == 0 && !ctx.graph.is_truncated_frontier(tu) {
            // Non-truncated terminal state stutters at itself.
            pre.insert(t);
        }
        for (pred, _) in ctx.graph.in_edges(tu) {
            pre.insert(pred as usize);
        }
    }
    pre
}

/// Least fixpoint `E[phi U psi]` via reverse BFS from `psi` restricted to `phi`.
fn eval_eu(ctx: &EvalContext<'_>, phi: &FixedBitSet, psi: &FixedBitSet) -> FixedBitSet {
    let n = ctx.num_states;
    let mut sat = psi.clone();
    let mut queue: VecDeque<usize> = psi.ones().collect();
    while let Some(v) = queue.pop_front() {
        for (pred, _) in ctx.graph.in_edges(v as u32) {
            let pu = pred as usize;
            if phi.contains(pu) && !sat.contains(pu) {
                sat.insert(pu);
                queue.push_back(pu);
            }
        }
    }
    let _ = n;
    sat
}

struct FairSccInfo {
    fair_seeds: FixedBitSet,
    fair_sccs: Vec<Vec<usize>>,
}

/// Computes all verified fair nontrivial SCCs (and fair non-truncated stuttering sinks)
/// inside `phi` using iterative Tarjan SCC decomposition with Compassion trigger pruning.
fn compute_fair_sccs(ctx: &EvalContext<'_>, phi: &FixedBitSet, fair: &[FairSpec]) -> FairSccInfo {
    let n = ctx.num_states;
    if n == 0 || phi.count_ones(..) == 0 {
        return FairSccInfo {
            fair_seeds: FixedBitSet::with_capacity(n),
            fair_sccs: Vec::new(),
        };
    }

    // Iterative Tarjan SCC on subgraph induced by `phi`.
    // For Compassion constraints `GF(trigger) -> GF(response)`, prune violating trigger states
    // inside candidate SCCs until every remaining nontrivial SCC satisfies all Justice + Compassion.
    let mut active = phi.clone();
    loop {
        let sccs = tarjan_scc_induced(ctx, &active);
        let mut fair_seeds = FixedBitSet::with_capacity(n);
        let mut fair_sccs = Vec::new();
        let mut removed_for_compassion = false;

        for scc in sccs {
            let is_nontrivial = if scc.len() > 1 {
                true
            } else {
                let s = scc[0];
                // Sink state stutters (`out_degree == 0` when not truncated), OR explicit self-loop exists.
                (ctx.graph.out_degree(s as u32) == 0 && !ctx.graph.is_truncated_frontier(s as u32))
                    || ctx
                        .graph
                        .out_edges(s as u32)
                        .any(|(d, _)| d as usize == s)
            };
            if !is_nontrivial {
                continue;
            }

            // Check weak fairness (Justice): SCC must intersect every justice set.
            let mut ok_justice = true;
            for f in fair {
                if let FairSpec::Justice(jset) = f
                    && !scc.iter().any(|&s| jset.contains(s))
                {
                    ok_justice = false;
                    break;
                }
            }
            if !ok_justice {
                continue;
            }

            // Check strong fairness (Compassion): if SCC intersects `trigger` and does NOT
            // intersect `response`, remove `SCC & trigger` and re-decompose!
            let mut failed_compassion = false;
            for f in fair {
                if let FairSpec::Compassion { trigger, response } = f {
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
            return FairSccInfo {
                fair_seeds,
                fair_sccs,
            };
        }
    }
}

/// Greatest fixpoint `EG_fair(phi)` computed via iterative Tarjan SCC over the subgraph
/// induced by `phi` (including stuttering self-loops on sink states), keeping all states
/// that can reach a fair nontrivial SCC (or a fair sink state).
fn eval_eg_fair(ctx: &EvalContext<'_>, phi: &FixedBitSet, fair: &[FairSpec]) -> FixedBitSet {
    let n = ctx.num_states;
    if n == 0 || phi.count_ones(..) == 0 {
        return FixedBitSet::with_capacity(n);
    }
    let info = compute_fair_sccs(ctx, phi, fair);
    eval_eu(ctx, phi, &info.fair_seeds)
}

fn tarjan_scc_induced(ctx: &EvalContext<'_>, active: &FixedBitSet) -> Vec<Vec<usize>> {
    let n = ctx.num_states;
    let mut index = vec![u32::MAX; n];
    let mut lowlink = vec![u32::MAX; n];
    let mut on_stack = FixedBitSet::with_capacity(n);
    let mut stack: Vec<usize> = Vec::new();
    let mut next_idx = 0u32;
    let mut sccs = Vec::new();

    struct Frame {
        v: usize,
        edge_pos: usize,
        edges: Vec<usize>,
    }

    for start in active.ones() {
        if index[start] != u32::MAX {
            continue;
        }
        let mut call_stack: Vec<Frame> = Vec::new();
        index[start] = next_idx;
        lowlink[start] = next_idx;
        next_idx += 1;
        stack.push(start);
        on_stack.insert(start);
        let edges = ctx
            .graph
            .out_edges(start as u32)
            .map(|(d, _)| d as usize)
            .filter(|d| active.contains(*d))
            .collect();
        call_stack.push(Frame {
            v: start,
            edge_pos: 0,
            edges,
        });

        while let Some(frame) = call_stack.last_mut() {
            if frame.edge_pos < frame.edges.len() {
                let w = frame.edges[frame.edge_pos];
                frame.edge_pos += 1;
                if index[w] == u32::MAX {
                    index[w] = next_idx;
                    lowlink[w] = next_idx;
                    next_idx += 1;
                    stack.push(w);
                    on_stack.insert(w);
                    let w_edges = ctx
                        .graph
                        .out_edges(w as u32)
                        .map(|(d, _)| d as usize)
                        .filter(|d| active.contains(*d))
                        .collect();
                    call_stack.push(Frame {
                        v: w,
                        edge_pos: 0,
                        edges: w_edges,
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

fn check_implication_vacuity(
    ctx: &EvalContext<'_>,
    formula: &CtlFormula,
    fair: &[FairSpec],
) -> bool {
    match formula {
        CtlFormula::AG(inner) => match &**inner {
            CtlFormula::Implies(antecedent, _) => {
                let sat = eval_ctl_rec(ctx, antecedent, fair);
                sat.count_ones(..) == 0
            }
            _ => false,
        },
        CtlFormula::Implies(antecedent, _) => {
            let sat = eval_ctl_rec(ctx, antecedent, fair);
            !sat.contains(ctx.graph.initial as usize)
        }
        _ => false,
    }
}

fn build_counterexample(
    ctx: &EvalContext<'_>,
    formula: &CtlFormula,
    _sat: &FixedBitSet,
    fair: &[FairSpec],
) -> Option<WitnessTrace> {
    let init = ctx.graph.initial;
    match formula {
        CtlFormula::AG(phi) => {
            // Find shortest path from initial to a state violating `phi`.
            let phi_sat = eval_ctl_rec(ctx, phi, fair);
            let mut bad = phi_sat;
            bad.toggle_range(..);
            if !fair.is_empty() {
                let fair_states = eval_eg_fair(ctx, &all_states(ctx.num_states), fair);
                bad.intersect_with(&fair_states);
            }
            shortest_path_to_any(ctx, init, &bad, "AG(phi) violated")
        }
        CtlFormula::AF(phi) => {
            // Counterexample to `AF(phi)` is a fair lasso path staying inside `!phi` forever!
            let mut not_phi = eval_ctl_rec(ctx, phi, fair);
            not_phi.toggle_range(..);
            let eg_states = eval_eg_fair(ctx, &not_phi, fair);
            build_eg_witness_from(
                ctx,
                init,
                &not_phi,
                &eg_states,
                fair,
                "AF(phi) violated (fair non-progress lasso)",
            )
        }
        CtlFormula::AX(phi) => {
            let mut not_phi = eval_ctl_rec(ctx, phi, fair);
            not_phi.toggle_range(..);
            if !fair.is_empty() {
                let fair_states = eval_eg_fair(ctx, &all_states(ctx.num_states), fair);
                not_phi.intersect_with(&fair_states);
            }
            for (d, tid) in ctx.graph.out_edges(init) {
                if not_phi.contains(d as usize) {
                    return Some(WitnessTrace::finite(
                        vec![TraceStep {
                            from_state: init,
                            trans: tid,
                            to_state: d,
                        }],
                        d,
                        "AX(phi) violated at successor",
                    ));
                }
            }
            // Non-truncated sink states stutter at themselves under `pre_exists`.
            if ctx.graph.out_degree(init) == 0
                && !ctx.graph.is_truncated_frontier(init)
                && not_phi.contains(init as usize)
            {
                return Some(WitnessTrace::finite(
                    Vec::new(),
                    init,
                    "AX(phi) violated on stuttering sink state",
                ));
            }
            None
        }
        CtlFormula::AU(phi, psi) => {
            // A[phi U psi] = !(E[!psi U (!phi & !psi)] | EG_fair(!psi))
            let phi_sat = eval_ctl_rec(ctx, phi, fair);
            let psi_sat = eval_ctl_rec(ctx, psi, fair);
            let mut not_psi = psi_sat;
            not_psi.toggle_range(..);
            let mut both_false = phi_sat;
            both_false.toggle_range(..);
            both_false.intersect_with(&not_psi);
            if !fair.is_empty() {
                let fair_states = eval_eg_fair(ctx, &all_states(ctx.num_states), fair);
                both_false.intersect_with(&fair_states);
            }
            let eu = eval_eu(ctx, &not_psi, &both_false);
            if eu.contains(init as usize) {
                return shortest_restricted_path_to_any(
                    ctx,
                    init,
                    &not_psi,
                    &both_false,
                    "A[phi U psi] violated (phi fails before psi)",
                );
            }
            let eg = eval_eg_fair(ctx, &not_psi, fair);
            build_eg_witness_from(
                ctx,
                init,
                &not_psi,
                &eg,
                fair,
                "A[phi U psi] violated (fair path never satisfies psi)",
            )
        }
        CtlFormula::Atom(AtomPred::True) => None,
        _ => Some(WitnessTrace::finite(
            Vec::new(),
            init,
            "formula violated at initial state",
        )),
    }
}

/// Shortest BFS witness trace from `start` to any state in `targets`.
pub fn shortest_path_to_any(
    ctx: &EvalContext<'_>,
    start: u32,
    targets: &FixedBitSet,
    note: &str,
) -> Option<WitnessTrace> {
    if targets.contains(start as usize) {
        return Some(WitnessTrace::finite(Vec::new(), start, note));
    }
    if start == ctx.graph.initial && targets.count_ones(..) == 1 {
        // Single-target fast path using the exact BFS shortest-path tree rooted at `initial`.
        if let Some(only) = targets.ones().next() {
            let raw = ctx.graph.shortest_trace_to(only as u32);
            if !raw.is_empty() {
                return Some(WitnessTrace::from_path(&raw, note));
            }
        }
    }
    // General multi-target BFS guarantees a true minimum-hop path regardless of state ID ordering.
    let mut visited = FixedBitSet::with_capacity(ctx.num_states);
    let mut parent: Vec<Option<(u32, TransId)>> = vec![None; ctx.num_states];
    let mut q = VecDeque::new();
    visited.insert(start as usize);
    q.push_back(start);

    while let Some(u) = q.pop_front() {
        for (v, tid) in ctx.graph.out_edges(u) {
            let vu = v as usize;
            if !visited.contains(vu) {
                visited.insert(vu);
                parent[vu] = Some((u, tid));
                if targets.contains(vu) {
                    let mut steps = Vec::new();
                    let mut cur = v;
                    while let Some((p, t)) = parent[cur as usize] {
                        steps.push(TraceStep {
                            from_state: p,
                            trans: t,
                            to_state: cur,
                        });
                        if p == start {
                            break;
                        }
                        cur = p;
                    }
                    steps.reverse();
                    return Some(WitnessTrace::finite(steps, v, note));
                }
                q.push_back(v);
            }
        }
    }
    None
}

/// Shortest BFS path from `start` to any state in `targets` whose prefix states all satisfy `allowed`.
fn shortest_restricted_path_to_any(
    ctx: &EvalContext<'_>,
    start: u32,
    allowed: &FixedBitSet,
    targets: &FixedBitSet,
    note: &str,
) -> Option<WitnessTrace> {
    if targets.contains(start as usize) {
        return Some(WitnessTrace::finite(Vec::new(), start, note));
    }
    if !allowed.contains(start as usize) {
        return None;
    }
    let mut visited = FixedBitSet::with_capacity(ctx.num_states);
    let mut parent: Vec<Option<(u32, TransId)>> = vec![None; ctx.num_states];
    let mut q = VecDeque::new();
    visited.insert(start as usize);
    q.push_back(start);

    while let Some(u) = q.pop_front() {
        for (v, tid) in ctx.graph.out_edges(u) {
            let vu = v as usize;
            if targets.contains(vu) {
                let mut steps = vec![TraceStep {
                    from_state: u,
                    trans: tid,
                    to_state: v,
                }];
                let mut cur = u;
                while cur != start {
                    let Some((p, t)) = parent[cur as usize] else {
                        break;
                    };
                    steps.push(TraceStep {
                        from_state: p,
                        trans: t,
                        to_state: cur,
                    });
                    cur = p;
                }
                steps.reverse();
                return Some(WitnessTrace::finite(steps, v, note));
            }
            if allowed.contains(vu) && !visited.contains(vu) {
                visited.insert(vu);
                parent[vu] = Some((u, tid));
                q.push_back(v);
            }
        }
    }
    None
}

/// Shortest path strictly inside `scc_set` from `start` to any state in `targets`
/// (optionally requiring at least one edge when `require_nonempty` is true).
fn shortest_path_inside_scc(
    ctx: &EvalContext<'_>,
    start: u32,
    scc_set: &FixedBitSet,
    targets: &FixedBitSet,
    require_nonempty: bool,
) -> Option<(Vec<TraceStep>, u32)> {
    if !require_nonempty && targets.contains(start as usize) {
        return Some((Vec::new(), start));
    }
    let mut visited = FixedBitSet::with_capacity(ctx.num_states);
    let mut parent: Vec<Option<(u32, TransId)>> = vec![None; ctx.num_states];
    let mut q = VecDeque::new();
    if !require_nonempty {
        visited.insert(start as usize);
    }
    q.push_back(start);

    while let Some(u) = q.pop_front() {
        for (v, tid) in ctx.graph.out_edges(u) {
            let vu = v as usize;
            if !scc_set.contains(vu) {
                continue;
            }
            if targets.contains(vu) {
                let mut steps = vec![TraceStep {
                    from_state: u,
                    trans: tid,
                    to_state: v,
                }];
                let mut cur = u;
                while cur != start {
                    let Some((p, t)) = parent[cur as usize] else {
                        break;
                    };
                    steps.push(TraceStep {
                        from_state: p,
                        trans: t,
                        to_state: cur,
                    });
                    cur = p;
                }
                steps.reverse();
                return Some((steps, v));
            }
            if !visited.contains(vu) {
                visited.insert(vu);
                parent[vu] = Some((u, tid));
                q.push_back(v);
            }
        }
    }
    None
}

/// Constructs a verified fair lasso witness for `EG_fair(allowed)` starting at `start`:
/// 1. Routes a shortest stem inside `allowed` to a verified fair SCC (`compute_fair_sccs`).
/// 2. Inside that fair SCC, builds a closed cycle visiting every `Justice` set and responding
///    to every `Compassion` trigger encountered along the cycle (or stutters cleanly if `entry`
///    is a fair non-truncated sink).
fn build_eg_witness_from(
    ctx: &EvalContext<'_>,
    start: u32,
    allowed: &FixedBitSet,
    eg_states: &FixedBitSet,
    fair: &[FairSpec],
    note: &str,
) -> Option<WitnessTrace> {
    if !eg_states.contains(start as usize) {
        return None;
    }

    let info = compute_fair_sccs(ctx, allowed, fair);
    let stem = shortest_restricted_path_to_any(ctx, start, allowed, &info.fair_seeds, note)?;
    let entry = stem.terminal_state;
    let entry_usize = entry as usize;
    let mut steps = stem.steps;
    let stem_len = steps.len();

    let scc = info
        .fair_sccs
        .iter()
        .find(|comp| comp.contains(&entry_usize))?;

    let has_explicit_self_loop = ctx
        .graph
        .out_edges(entry)
        .any(|(d, _)| d == entry);
    if scc.len() == 1 && !has_explicit_self_loop {
        // Fair non-truncated stuttering sink.
        return Some(WitnessTrace::lasso(steps, stem_len, entry, note));
    }

    let mut scc_set = FixedBitSet::with_capacity(ctx.num_states);
    for &s in scc {
        scc_set.insert(s);
    }

    let mut visited_in_cycle = FixedBitSet::with_capacity(ctx.num_states);
    visited_in_cycle.insert(entry_usize);
    let mut cycle_steps: Vec<TraceStep> = Vec::new();
    let mut cur = entry;

    // Phase 1: visit at least one state inside every Justice set.
    let justice_sets: Vec<&FixedBitSet> = fair
        .iter()
        .filter_map(|f| match f {
            FairSpec::Justice(js) => Some(js),
            FairSpec::Compassion { .. } => None,
        })
        .collect();

    loop {
        let mut union_missing = FixedBitSet::with_capacity(ctx.num_states);
        let mut any_missing = false;
        for &jset in &justice_sets {
            if visited_in_cycle.is_disjoint(jset) {
                any_missing = true;
                let mut in_scc = jset.clone();
                in_scc.intersect_with(&scc_set);
                union_missing.union_with(&in_scc);
            }
        }
        if !any_missing {
            break;
        }
        let Some((seg, next_cur)) =
            shortest_path_inside_scc(ctx, cur, &scc_set, &union_missing, false)
        else {
            break;
        };
        for st in &seg {
            visited_in_cycle.insert(st.from_state as usize);
            visited_in_cycle.insert(st.to_state as usize);
        }
        cycle_steps.extend(seg);
        cur = next_cur;
    }

    // Ensure at least one explicit edge in the cycle when `scc` has explicit internal edges.
    let mut entry_target = FixedBitSet::with_capacity(ctx.num_states);
    entry_target.insert(entry_usize);
    if cycle_steps.is_empty()
        && let Some((seg, _)) =
            shortest_path_inside_scc(ctx, entry, &scc_set, &entry_target, true)
    {
        for st in &seg {
            visited_in_cycle.insert(st.from_state as usize);
            visited_in_cycle.insert(st.to_state as usize);
        }
        cycle_steps.extend(seg);
        cur = entry;
    }

    // Phase 2: satisfy every triggered Compassion response and close back to `entry`.
    loop {
        let mut progress = false;
        loop {
            let mut missing_resp = FixedBitSet::with_capacity(ctx.num_states);
            let mut any_missing = false;
            for f in fair {
                if let FairSpec::Compassion { trigger, response } = f
                    && !visited_in_cycle.is_disjoint(trigger)
                    && visited_in_cycle.is_disjoint(response)
                {
                    any_missing = true;
                    let mut in_scc = response.clone();
                    in_scc.intersect_with(&scc_set);
                    missing_resp.union_with(&in_scc);
                }
            }
            if !any_missing {
                break;
            }
            let Some((seg, next_cur)) =
                shortest_path_inside_scc(ctx, cur, &scc_set, &missing_resp, false)
            else {
                break;
            };
            progress = true;
            for st in &seg {
                visited_in_cycle.insert(st.from_state as usize);
                visited_in_cycle.insert(st.to_state as usize);
            }
            cycle_steps.extend(seg);
            cur = next_cur;
        }

        if cur != entry {
            if let Some((seg, _)) =
                shortest_path_inside_scc(ctx, cur, &scc_set, &entry_target, false)
            {
                for st in &seg {
                    visited_in_cycle.insert(st.from_state as usize);
                    visited_in_cycle.insert(st.to_state as usize);
                }
                cycle_steps.extend(seg);
            }
            cur = entry;
        }

        let all_compassion_met = fair.iter().all(|f| match f {
            FairSpec::Justice(_) => true,
            FairSpec::Compassion { trigger, response } => {
                visited_in_cycle.is_disjoint(trigger) || !visited_in_cycle.is_disjoint(response)
            }
        });
        if all_compassion_met || !progress {
            break;
        }
    }

    steps.extend(cycle_steps);
    Some(WitnessTrace::lasso(steps, stem_len, entry, note))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::{ExploreConfig, explore};
    use crate::ir::{DiagnosticDb, ExecUnitKind, NetBuilder, PlaceRoleKind, SemanticAction, SourceAnchorId};

    #[test]
    fn ctl_and_fair_ctl_detect_starvation_and_deadlock() {
        let mut db = DiagnosticDb::new();
        let s0 = db.intern("t0");
        let s1 = db.intern("t1");
        let u0 = db.add_exec_unit(ExecUnitKind::OsThread, "t0".into(), s0, SourceAnchorId::NONE);
        let u1 = db.add_exec_unit(ExecUnitKind::OsThread, "t1".into(), s1, SourceAnchorId::NONE);
        let res = db.add_resource("mtx".into(), None, crate::ir::ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

        let mut b = NetBuilder::new();
        let p0_idle = b.add_place("p0_idle".into(), PlaceRoleKind::Control(u0), 1, None, SourceAnchorId::NONE);
        let p0_wait = b.add_place("p0_wait".into(), PlaceRoleKind::ContendWait { unit: u0, res }, 0, None, SourceAnchorId::NONE);
        let p0_end = b.add_place("p0_end".into(), PlaceRoleKind::FuncEnd(u0), 0, None, SourceAnchorId::NONE);

        let p1_loop = b.add_place("p1_loop".into(), PlaceRoleKind::Control(u1), 1, None, SourceAnchorId::NONE);
        let p1_hold = b.add_place("p1_hold".into(), PlaceRoleKind::Control(u1), 0, None, SourceAnchorId::NONE);
        let p_mtx = b.add_place("mtx".into(), PlaceRoleKind::ResourcePool(res), 1, Some(1), SourceAnchorId::NONE);

        // t1 can lock & unlock forever, starving t0 unless fairness applies!
        let t1_lock = b.add_transition("t1_lock".into(), Some(u1), SemanticAction::AcquireEnter { unit: u1, res, is_write: true }, SourceAnchorId::NONE);
        b.add_input(p1_loop, t1_lock, 1);
        b.add_input(p_mtx, t1_lock, 1);
        b.add_output(t1_lock, p1_hold, 1);

        let t1_unlock = b.add_transition("t1_unlock".into(), Some(u1), SemanticAction::Release { unit: u1, res, is_write: true, is_cleanup: false }, SourceAnchorId::NONE);
        b.add_input(p1_hold, t1_unlock, 1);
        b.add_output(t1_unlock, p1_loop, 1);
        b.add_output(t1_unlock, p_mtx, 1);

        // t0 enters wait and tries to acquire mtx
        let t0_try = b.add_transition("t0_try".into(), Some(u0), SemanticAction::AcquireTry { unit: u0, res, is_write: true }, SourceAnchorId::NONE);
        b.add_input(p0_idle, t0_try, 1);
        b.add_output(t0_try, p0_wait, 1);

        let t0_enter = b.add_transition("t0_enter".into(), Some(u0), SemanticAction::AcquireEnter { unit: u0, res, is_write: true }, SourceAnchorId::NONE);
        b.add_input(p0_wait, t0_enter, 1);
        b.add_input(p_mtx, t0_enter, 1);
        b.add_output(t0_enter, p0_end, 1);
        b.add_output(t0_enter, p_mtx, 1);

        let net = b.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let ctx = EvalContext::new(&net, &db, &graph);

        let prop = CtlFormula::AG(Box::new(CtlFormula::Implies(
            Box::new(CtlFormula::Atom(AtomPred::Contends {
                unit: crate::check::ast::UnitRef::Id(0),
                res: crate::check::ast::ResRef::Id(0),
            })),
            Box::new(CtlFormula::AF(Box::new(CtlFormula::Atom(AtomPred::UnitFinished(
                crate::check::ast::UnitRef::Id(0),
            ))))),
        )));

        // Unfair CTL: t1 can monopolize forever => AG(contends(0, mtx) -> AF(unit_finished(0))) FAILS!
        let r_unfair = check_ctl(&ctx, &prop, &[]);
        assert!(!r_unfair.holds);
        assert!(r_unfair.witness.is_some());

        // Under strong fairness: GF(p_mtx >= 1 && contends(0, mtx)) -> GF(unit_finished(0)) ...
        // Actually even simpler: Justice that p0_end is reached holds trivially once fair on u0 entering.
        let r_fair = check_ctl(
            &ctx,
            &prop,
            &[FairnessConstraint::Justice(crate::check::ast::LtlFormula::Atom(
                AtomPred::UnitFinished(crate::check::ast::UnitRef::Id(0)),
            ))],
        );
        assert!(r_fair.holds);
    }

    #[test]
    fn eg_fair_compassion_keeps_prefix_through_pruned_trigger_state() {
        let mut db = DiagnosticDb::new();
        let f_sym = db.intern("t0");
        let u0 = db.add_exec_unit(ExecUnitKind::OsThread, "t0".into(), f_sym, SourceAnchorId::NONE);

        let mut b = NetBuilder::new();
        let s0 = b.add_place("s0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let s1 = b.add_place("s1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let s2 = b.add_place("s2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let s3 = b.add_place("s3".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let s4 = b.add_place("s4".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);

        let t01 = b.add_transition("t01".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(s0, t01, 1);
        b.add_output(t01, s1, 1);

        // Unfair bad cycle S1 <-> S2 hitting trigger `s1 >= 1` without response `s4 >= 1`.
        let t12 = b.add_transition("t12".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(s1, t12, 1);
        b.add_output(t12, s2, 1);
        let t21 = b.add_transition("t21".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(s2, t21, 1);
        b.add_output(t21, s1, 1);

        // Escape from S1 to fair SCC S3 <-> S4 where neither hits trigger or S4 satisfies response.
        let t13 = b.add_transition("t13".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(s1, t13, 1);
        b.add_output(t13, s3, 1);
        let t34 = b.add_transition("t34".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(s3, t34, 1);
        b.add_output(t34, s4, 1);
        let t43 = b.add_transition("t43".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(s4, t43, 1);
        b.add_output(t43, s3, 1);

        let net = b.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let ctx = EvalContext::new(&net, &db, &graph);

        let fair = [FairnessConstraint::Compassion {
            trigger: crate::check::ast::LtlFormula::Atom(AtomPred::PlaceCard {
                place: crate::check::ast::PlaceRef::Name("s1".into()),
                op: crate::check::ast::CmpOp::Ge,
                value: 1,
            }),
            response: crate::check::ast::LtlFormula::Atom(AtomPred::PlaceCard {
                place: crate::check::ast::PlaceRef::Name("s4".into()),
                op: crate::check::ast::CmpOp::Ge,
                value: 1,
            }),
        }];
        let eg_true = CtlFormula::EG(Box::new(CtlFormula::Atom(AtomPred::True)));
        let res = check_ctl(&ctx, &eg_true, &fair);
        assert!(
            res.holds,
            "S0 reaches fair SCC S3<->S4 via trigger state S1; Compassion must not drop S1 from prefix"
        );
    }

    #[test]
    fn ctl_fairness_defensively_rejects_edge_and_temporal_constraints() {
        let mut db = DiagnosticDb::new();
        let f_sym = db.intern("t0");
        let u0 = db.add_exec_unit(ExecUnitKind::OsThread, "t0".into(), f_sym, SourceAnchorId::NONE);
        let mut b = NetBuilder::new();
        let p0 = b.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let t0 = b.add_transition("t0".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p0, t0, 1);
        b.add_output(t0, p0, 1);
        let net = b.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let ctx = EvalContext::new(&net, &db, &graph);

        let ag_false = CtlFormula::AG(Box::new(CtlFormula::Atom(AtomPred::False)));
        let edge_fair = [FairnessConstraint::Justice(crate::check::ast::LtlFormula::Atom(
            AtomPred::Fired(crate::check::ast::TransFilter::Any),
        ))];
        assert!(try_check_ctl(&ctx, &ag_false, &edge_fair).is_err());

        let temporal_fair = [FairnessConstraint::Justice(crate::check::ast::LtlFormula::F(
            Box::new(crate::check::ast::LtlFormula::Atom(AtomPred::True)),
        ))];
        assert!(try_check_ctl(&ctx, &ag_false, &temporal_fair).is_err());

        // Legacy `check_ctl` must NOT collapse `Justice(fired(any))` into `Justice(empty)`
        // and vacuously prove `AG(false)`.
        let legacy = check_ctl(&ctx, &ag_false, &edge_fair);
        assert!(!legacy.holds, "invalid edge fairness must not make AG(false) vacuously hold");
    }

    #[test]
    fn build_eg_witness_routes_to_fair_scc_and_visits_all_justice_sets() {
        let mut db = DiagnosticDb::new();
        let f_sym = db.intern("t0");
        let u0 = db.add_exec_unit(ExecUnitKind::OsThread, "t0".into(), f_sym, SourceAnchorId::NONE);

        // s0 has an UNFAIR self-loop (listed FIRST!) plus an edge to a 3-state fair SCC
        // `s1 -> s2 -> s3 -> s1` (and a shorter unfair sub-cycle `s1 -> s1` inside the fair SCC!).
        let mut b = NetBuilder::new();
        let p0 = b.add_place("s0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p1 = b.add_place("s1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p2 = b.add_place("s2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p3 = b.add_place("s3".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);

        let t00 = b.add_transition("t00".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p0, t00, 1);
        b.add_output(t00, p0, 1);

        let t01 = b.add_transition("t01".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p0, t01, 1);
        b.add_output(t01, p1, 1);

        let t11 = b.add_transition("t11".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p1, t11, 1);
        b.add_output(t11, p1, 1);

        let t12 = b.add_transition("t12".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p1, t12, 1);
        b.add_output(t12, p2, 1);

        let t23 = b.add_transition("t23".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p2, t23, 1);
        b.add_output(t23, p3, 1);

        let t31 = b.add_transition("t31".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p3, t31, 1);
        b.add_output(t31, p1, 1);

        let net = b.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let ctx = EvalContext::new(&net, &db, &graph);

        let j_s2 = FairnessConstraint::Justice(crate::check::ast::LtlFormula::Atom(AtomPred::PlaceCard {
            place: crate::check::ast::PlaceRef::Name("s2".into()),
            op: crate::check::ast::CmpOp::Eq,
            value: 1,
        }));
        let j_s3 = FairnessConstraint::Justice(crate::check::ast::LtlFormula::Atom(AtomPred::PlaceCard {
            place: crate::check::ast::PlaceRef::Name("s3".into()),
            op: crate::check::ast::CmpOp::Eq,
            value: 1,
        }));
        let res = check_ctl(
            &ctx,
            &CtlFormula::AF(Box::new(CtlFormula::Atom(AtomPred::False))),
            &[j_s2, j_s3],
        );
        assert!(!res.holds);
        let wit = res.witness.expect("expected fair lasso counterexample");
        let crate::check::ast::TraceKind::Lasso { stem_len } = wit.kind else {
            panic!("expected lasso witness, got {:?}", wit.kind);
        };
        let loop_steps = &wit.steps[stem_len..];
        assert!(!loop_steps.is_empty());
        let loop_states: Vec<u32> = loop_steps.iter().map(|s| s.to_state).collect();
        let hit_s2 = loop_states
            .iter()
            .any(|&s| graph.states[s as usize].tokens(&graph.layout, p2) > 0);
        let hit_s3 = loop_states
            .iter()
            .any(|&s| graph.states[s as usize].tokens(&graph.layout, p3) > 0);
        assert!(
            hit_s2 && hit_s3,
            "fair EG witness lasso must enter fair SCC and visit both Justice sets s2 and s3: {loop_steps:?}"
        );
    }

    #[test]
    fn ax_respects_fair_states_and_sink_stuttering_and_au_builds_finite_and_lasso_cex() {
        let mut db = DiagnosticDb::new();
        let f_sym = db.intern("t0");
        let u0 = db.add_exec_unit(ExecUnitKind::OsThread, "t0".into(), f_sym, SourceAnchorId::NONE);

        // 1. AX on a 1-state stuttering sink: `AX(false)` fails and must emit a witness.
        let mut b_sink = NetBuilder::new();
        let _ps = b_sink.add_place("ps".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let net_sink = b_sink.build();
        let g_sink = explore(&net_sink, &ExploreConfig::default(), &[]);
        let ctx_sink = EvalContext::new(&net_sink, &db, &g_sink);
        let r_sink = check_ctl(
            &ctx_sink,
            &CtlFormula::AX(Box::new(CtlFormula::Atom(AtomPred::False))),
            &[],
        );
        assert!(!r_sink.holds);
        assert!(
            r_sink.witness.is_some(),
            "AX(false) on a non-truncated stuttering sink must return a counterexample witness"
        );

        // 2. AX under fairness: s0 -> s_unfair (self-loop, unfair, violates phi) AND
        //    s0 -> s_fair (self-loop, fair, violates phi). Must witness s_fair, not s_unfair!
        let mut b_ax = NetBuilder::new();
        let p0 = b_ax.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p_unfair = b_ax.add_place("p_unfair".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_fair = b_ax.add_place("p_fair".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let t_to_unfair = b_ax.add_transition("to_unfair".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t_loop_unfair = b_ax.add_transition("loop_unfair".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t_to_fair = b_ax.add_transition("to_fair".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t_loop_fair = b_ax.add_transition("loop_fair".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b_ax.add_input(p0, t_to_unfair, 1);
        b_ax.add_output(t_to_unfair, p_unfair, 1);
        b_ax.add_input(p_unfair, t_loop_unfair, 1);
        b_ax.add_output(t_loop_unfair, p_unfair, 1);
        b_ax.add_input(p0, t_to_fair, 1);
        b_ax.add_output(t_to_fair, p_fair, 1);
        b_ax.add_input(p_fair, t_loop_fair, 1);
        b_ax.add_output(t_loop_fair, p_fair, 1);
        let net_ax = b_ax.build();
        let g_ax = explore(&net_ax, &ExploreConfig::default(), &[]);
        let ctx_ax = EvalContext::new(&net_ax, &db, &g_ax);
        let fair_pf = [FairnessConstraint::Justice(crate::check::ast::LtlFormula::Atom(
            AtomPred::PlaceCard {
                place: crate::check::ast::PlaceRef::Name("p_fair".into()),
                op: crate::check::ast::CmpOp::Eq,
                value: 1,
            },
        ))];
        let r_ax = check_ctl(
            &ctx_ax,
            &CtlFormula::AX(Box::new(CtlFormula::Atom(AtomPred::False))),
            &fair_pf,
        );
        assert!(!r_ax.holds);
        let w_ax = r_ax.witness.expect("expected fair AX counterexample");
        assert_eq!(w_ax.steps.len(), 1);
        assert_eq!(
            w_ax.steps[0].trans, t_to_fair,
            "AX counterexample must pick the fair violating successor, not the unfair one"
        );

        // 3. AU finite counterexample (`s0(phi) -> s1(phi) -> s2(!phi & !psi)`)
        //    and AU lasso counterexample (`s0(phi) -> s1(phi) <-> s1(phi)` never reaching psi).
        let mut b_au = NetBuilder::new();
        let a0 = b_au.add_place("a0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let a1 = b_au.add_place("a1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let a_bad = b_au.add_place("a_bad".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let t01 = b_au.add_transition("t01".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t12 = b_au.add_transition("t12".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b_au.add_input(a0, t01, 1);
        b_au.add_output(t01, a1, 1);
        b_au.add_input(a1, t12, 1);
        b_au.add_output(t12, a_bad, 1);
        let net_au = b_au.build();
        let g_au = explore(&net_au, &ExploreConfig::default(), &[]);
        let ctx_au = EvalContext::new(&net_au, &db, &g_au);
        let not_bad = CtlFormula::Atom(AtomPred::PlaceCard {
            place: crate::check::ast::PlaceRef::Name("a_bad".into()),
            op: crate::check::ast::CmpOp::Eq,
            value: 0,
        });
        let r_au_fin = check_ctl(
            &ctx_au,
            &CtlFormula::AU(Box::new(not_bad), Box::new(CtlFormula::Atom(AtomPred::False))),
            &[],
        );
        assert!(!r_au_fin.holds);
        let w_fin = r_au_fin.witness.expect("expected finite AU counterexample");
        assert_eq!(w_fin.steps.len(), 2, "expected 2-step finite AU counterexample to a_bad: {w_fin:?}");
        assert_eq!(
            g_au.states[w_fin.terminal_state as usize].tokens(&g_au.layout, a_bad),
            1
        );

        let r_au_inf = check_ctl(
            &ctx_ax,
            &CtlFormula::AU(
                Box::new(CtlFormula::Atom(AtomPred::True)),
                Box::new(CtlFormula::Atom(AtomPred::False)),
            ),
            &fair_pf,
        );
        assert!(!r_au_inf.holds);
        let w_inf = r_au_inf.witness.expect("expected infinite AU lasso counterexample");
        assert!(matches!(w_inf.kind, crate::check::ast::TraceKind::Lasso { .. }));
        assert!(
            w_inf.steps.iter().any(|st| st.trans == t_loop_fair),
            "infinite AU counterexample must loop in the fair SCC: {w_inf:?}"
        );
    }

    #[test]
    fn shortest_path_to_any_picks_true_minimum_hop_target_under_dfs_state_numbering() {
        let mut db = DiagnosticDb::new();
        let f_sym = db.intern("t0");
        let u0 = db.add_exec_unit(ExecUnitKind::OsThread, "t0".into(), f_sym, SourceAnchorId::NONE);

        // Two branches from p0:
        // - Short 1-step branch `t_short -> p_near` (listed first so DFS pops long branch first!)
        // - Long 3-step branch `t_l1 -> p_l1 -> p_l2 -> p_far` (listed second so DFS visits `p_far` BEFORE `p_near`, giving `p_far` a SMALLER state ID!)
        let mut b = NetBuilder::new();
        let p0 = b.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p_near = b.add_place("p_near".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_l1 = b.add_place("p_l1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_l2 = b.add_place("p_l2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_far = b.add_place("p_far".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);

        let t_short = b.add_transition("t_short".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p0, t_short, 1);
        b.add_output(t_short, p_near, 1);

        let t_l1 = b.add_transition("t_l1".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t_l2 = b.add_transition("t_l2".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t_l3 = b.add_transition("t_l3".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p0, t_l1, 1);
        b.add_output(t_l1, p_l1, 1);
        b.add_input(p_l1, t_l2, 1);
        b.add_output(t_l2, p_l2, 1);
        b.add_input(p_l2, t_l3, 1);
        b.add_output(t_l3, p_far, 1);

        let net = b.build();
        let graph = explore(
            &net,
            &ExploreConfig {
                strategy: crate::engine::SearchStrategy::Dfs,
                ..ExploreConfig::default()
            },
            &[],
        );
        let ctx = EvalContext::new(&net, &db, &graph);

        let mut targets = FixedBitSet::with_capacity(ctx.num_states);
        for s in 0..ctx.num_states {
            if graph.states[s].tokens(&graph.layout, p_near) > 0
                || graph.states[s].tokens(&graph.layout, p_far) > 0
            {
                targets.insert(s);
            }
        }
        assert_eq!(targets.count_ones(..), 2);
        let wit = shortest_path_to_any(&ctx, graph.initial, &targets, "min path").unwrap();
        assert_eq!(
            wit.steps.len(),
            1,
            "shortest_path_to_any must pick true 1-step target p_near even if p_far has smaller state ID: {wit:?}"
        );
        assert_eq!(wit.steps[0].trans, t_short);
    }
}
