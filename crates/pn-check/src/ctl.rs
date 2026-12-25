use std::collections::VecDeque;

use fixedbitset::FixedBitSet;
use pn_ir::TransId;

use crate::ast::{AtomPred, CtlFormula, FairnessConstraint, TraceStep, WitnessTrace};
use crate::eval_ctx::EvalContext;

/// Result of CTL / Fair-CTL verification over a finite state graph.
#[derive(Debug, Clone)]
pub struct CtlCheckResult {
    /// Whether the formula holds at `graph.initial`.
    pub holds: bool,
    /// States where the formula holds (`sat_states[s]` is true iff `s |= formula`).
    pub sat_states: FixedBitSet,
    /// Optional witness (when checking `EF` / `EG` that holds) or counterexample
    /// (when checking `AG` / `AF` that fails).
    pub witness: Option<WitnessTrace>,
    /// Vacuity warning: e.g. checking `AG(p -> AF q)` where `p` never held anywhere.
    pub vacuous: bool,
}

/// Evaluates a CTL formula with optional weak/strong fairness constraints over `EvalContext`.
/// Uses `FixedBitSet` fixpoint iteration and iterative Tarjan SCC for `EG` / `EG_fair`.
pub fn check_ctl(
    ctx: &EvalContext<'_>,
    formula: &CtlFormula,
    fairness: &[FairnessConstraint],
) -> CtlCheckResult {
    let fair_sets = resolve_fairness_state_sets(ctx, fairness);
    let sat_states = eval_ctl_rec(ctx, formula, &fair_sets);
    let init = ctx.graph.initial as usize;
    let holds = init < ctx.num_states && sat_states.contains(init);

    let vacuous = check_implication_vacuity(ctx, formula, &fair_sets);

    let witness = if !holds {
        build_counterexample(ctx, formula, &sat_states, &fair_sets)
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

fn resolve_fairness_state_sets(
    ctx: &EvalContext<'_>,
    fairness: &[FairnessConstraint],
) -> Vec<FairSpec> {
    fairness
        .iter()
        .filter_map(|fc| match fc {
            FairnessConstraint::Justice(ltl) => {
                ltl_to_state_pred(ltl).map(|ctl| FairSpec::Justice(eval_ctl_rec(ctx, &ctl, &[])))
            }
            FairnessConstraint::Compassion { trigger, response } => {
                let t = ltl_to_state_pred(trigger)?;
                let r = ltl_to_state_pred(response)?;
                Some(FairSpec::Compassion {
                    trigger: eval_ctl_rec(ctx, &t, &[]),
                    response: eval_ctl_rec(ctx, &r, &[]),
                })
            }
        })
        .collect()
}

fn ltl_to_state_pred(ltl: &crate::ast::LtlFormula) -> Option<CtlFormula> {
    use crate::ast::LtlFormula;
    match ltl {
        LtlFormula::Atom(a) => Some(CtlFormula::Atom(a.clone())),
        LtlFormula::Not(x) => Some(CtlFormula::Not(Box::new(ltl_to_state_pred(x)?))),
        LtlFormula::And(a, b) => Some(CtlFormula::And(
            Box::new(ltl_to_state_pred(a)?),
            Box::new(ltl_to_state_pred(b)?),
        )),
        LtlFormula::Or(a, b) => Some(CtlFormula::Or(
            Box::new(ltl_to_state_pred(a)?),
            Box::new(ltl_to_state_pred(b)?),
        )),
        LtlFormula::Implies(a, b) => Some(CtlFormula::Implies(
            Box::new(ltl_to_state_pred(a)?),
            Box::new(ltl_to_state_pred(b)?),
        )),
        _ => None,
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

/// Greatest fixpoint `EG_fair(phi)` computed via iterative Tarjan SCC over the subgraph
/// induced by `phi` (including stuttering self-loops on sink states), keeping all states
/// that can reach a fair nontrivial SCC (or a fair sink state).
fn eval_eg_fair(ctx: &EvalContext<'_>, phi: &FixedBitSet, fair: &[FairSpec]) -> FixedBitSet {
    let n = ctx.num_states;
    if n == 0 || phi.count_ones(..) == 0 {
        return FixedBitSet::with_capacity(n);
    }

    // Iterative Tarjan SCC on subgraph induced by `phi`.
    // For Compassion constraints `GF(trigger) -> GF(response)`, we prune violating states inside
    // candidate SCCs iteratively until all remaining SCCs satisfy every Justice + Compassion.
    let mut active = phi.clone();
    loop {
        let sccs = tarjan_scc_induced(ctx, &active);
        let mut fair_sccs_seeds = FixedBitSet::with_capacity(n);
        let mut removed_for_compassion = false;

        for scc in &sccs {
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
                        for &s in scc {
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

            for &s in scc {
                fair_sccs_seeds.insert(s);
            }
        }

        if !removed_for_compassion {
            return eval_eu(ctx, phi, &fair_sccs_seeds);
        }
    }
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
            // Counterexample to `AF(phi)` is a lasso path staying inside `!phi` forever!
            let mut not_phi = eval_ctl_rec(ctx, phi, fair);
            not_phi.toggle_range(..);
            let eg_states = eval_eg_fair(ctx, &not_phi, fair);
            build_eg_witness_from(ctx, init, &not_phi, &eg_states, fair, "AF(phi) violated (fair non-progress lasso)")
        }
        CtlFormula::AX(phi) => {
            let phi_sat = eval_ctl_rec(ctx, phi, fair);
            for (d, tid) in ctx.graph.out_edges(init) {
                if !phi_sat.contains(d as usize) {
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
            None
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
    if start == ctx.graph.initial {
        // Fast path: pick the target with shortest BFS depth via precomputed `bfs_parent`!
        for t in targets.ones() {
            let tu = t as u32;
            let raw = ctx.graph.shortest_trace_to(tu);
            if !raw.is_empty() {
                return Some(WitnessTrace::from_path(&raw, note));
            }
        }
    }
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

fn build_eg_witness_from(
    ctx: &EvalContext<'_>,
    start: u32,
    allowed: &FixedBitSet,
    eg_states: &FixedBitSet,
    _fair: &[FairSpec],
    note: &str,
) -> Option<WitnessTrace> {
    if !eg_states.contains(start as usize) {
        return None;
    }
    // Walk inside `eg_states & allowed` until revisiting a node or hitting a sink state!
    let mut seen: Vec<u32> = Vec::new();
    let mut steps: Vec<TraceStep> = Vec::new();
    let mut cur = start;
    seen.push(cur);

    for _ in 0..=ctx.num_states {
        if ctx.graph.out_degree(cur) == 0 {
            return Some(WitnessTrace::lasso(steps.clone(), steps.len(), cur, note));
        }
        let next = ctx
            .graph
            .out_edges(cur)
            .find(|&(d, _)| allowed.contains(d as usize) && eg_states.contains(d as usize))
            .or_else(|| ctx.graph.out_edges(cur).next());
        let Some((d, tid)) = next else {
            break;
        };
        steps.push(TraceStep {
            from_state: cur,
            trans: tid,
            to_state: d,
        });
        if let Some(pos) = seen.iter().position(|&x| x == d) {
            return Some(WitnessTrace::lasso(steps, pos, d, note));
        }
        seen.push(d);
        cur = d;
    }
    Some(WitnessTrace::finite(steps, cur, note))
}

#[cfg(test)]
mod tests {
    use super::*;
    use pn_engine::{ExploreConfig, explore};
    use pn_ir::{DiagnosticDb, ExecUnitKind, NetBuilder, PlaceRoleKind, SemanticAction, SourceAnchorId};

    #[test]
    fn ctl_and_fair_ctl_detect_starvation_and_deadlock() {
        let mut db = DiagnosticDb::new();
        let s0 = db.intern("t0");
        let s1 = db.intern("t1");
        let u0 = db.add_exec_unit(ExecUnitKind::OsThread, "t0".into(), s0, SourceAnchorId::NONE);
        let u1 = db.add_exec_unit(ExecUnitKind::OsThread, "t1".into(), s1, SourceAnchorId::NONE);
        let res = db.add_resource("mtx".into(), None, pn_ir::ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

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
                unit: crate::ast::UnitRef::Id(0),
                res: crate::ast::ResRef::Id(0),
            })),
            Box::new(CtlFormula::AF(Box::new(CtlFormula::Atom(AtomPred::UnitFinished(
                crate::ast::UnitRef::Id(0),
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
            &[FairnessConstraint::Justice(crate::ast::LtlFormula::Atom(
                AtomPred::UnitFinished(crate::ast::UnitRef::Id(0)),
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
            trigger: crate::ast::LtlFormula::Atom(AtomPred::PlaceCard {
                place: crate::ast::PlaceRef::Name("s1".into()),
                op: crate::ast::CmpOp::Ge,
                value: 1,
            }),
            response: crate::ast::LtlFormula::Atom(AtomPred::PlaceCard {
                place: crate::ast::PlaceRef::Name("s4".into()),
                op: crate::ast::CmpOp::Ge,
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
}
