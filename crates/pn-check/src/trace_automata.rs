use std::collections::VecDeque;

use pn_ir::{ExecUnitId, ResourceId, SemanticAction, SourceAnchorId, TransId};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::ast::{TraceStep, WitnessTrace};
use crate::eval_ctx::EvalContext;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AtomicityPattern {
    /// AV1: Victim Load -> Intruder Store -> Victim Store (check-then-act / lost update)
    Av1LoadStoreStore,
    /// AV2: Victim Store -> Intruder Store -> Victim Load (stale read after own write)
    Av2StoreStoreLoad,
    /// AV3: Victim Load -> Intruder Store -> Victim Load (non-repeatable read)
    Av3LoadStoreLoad,
    /// Cross-`.await` suspension breaking an atomic read/write sequence in an async task.
    AsyncAwaitInterruption,
}

impl AtomicityPattern {
    pub fn code(self) -> &'static str {
        match self {
            Self::Av1LoadStoreStore => "AV1",
            Self::Av2StoreStoreLoad => "AV2",
            Self::Av3LoadStoreLoad => "AV3",
            Self::AsyncAwaitInterruption => "AsyncAwaitAV",
        }
    }
}

#[derive(Debug, Clone)]
pub struct AtomicityWitness {
    pub pattern: AtomicityPattern,
    pub resource: ResourceId,
    pub victim_unit: ExecUnitId,
    pub intruder_unit: ExecUnitId,
    pub op1_trans: TransId,
    pub op2_trans: TransId,
    pub op3_trans: TransId,
    pub op1_anchor: SourceAnchorId,
    pub op2_anchor: SourceAnchorId,
    pub op3_anchor: SourceAnchorId,
    pub trace: WitnessTrace,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum EvKind {
    Load,
    Store,
}

#[derive(Debug, Clone, Copy)]
struct TransEvent {
    unit: ExecUnitId,
    res: ResourceId,
    kind: EvKind,
}

fn extract_atomic_event(net: &pn_ir::CompiledNet, tid: TransId) -> Option<TransEvent> {
    let tm = &net.transitions[tid.index()];
    match tm.action {
        SemanticAction::AtomicLoad { unit, res, .. } => Some(TransEvent {
            unit,
            res,
            kind: EvKind::Load,
        }),
        SemanticAction::AtomicStore { unit, res, .. }
        | SemanticAction::AtomicRmw { unit, res, .. } => Some(TransEvent {
            unit,
            res,
            kind: EvKind::Store,
        }),
        _ => None,
    }
}

/// Parametric flat-array DFA search over `CsrStateGraph` finding shortest witnesses for
/// AV1, AV2, AV3, and cross-`.await` atomicity violations.
pub fn find_atomicity_violations(ctx: &EvalContext<'_>) -> Vec<AtomicityWitness> {
    if ctx.num_states == 0 {
        return Vec::new();
    }

    // Group atomic transitions by resource and identify candidate victim units.
    let mut by_res_unit: FxHashMap<ResourceId, FxHashSet<ExecUnitId>> = FxHashMap::default();
    let mut res_trans_events: Vec<Option<TransEvent>> = Vec::with_capacity(ctx.net.transitions.len());
    for tm in &ctx.net.transitions {
        let ev = extract_atomic_event(ctx.net, tm.id);
        if let Some(e) = ev {
            by_res_unit.entry(e.res).or_default().insert(e.unit);
        }
        res_trans_events.push(ev);
    }

    if by_res_unit.is_empty() {
        return Vec::new();
    }

    let n = ctx.num_states;
    let mut witnesses = Vec::new();
    let mut dedup_keys: FxHashSet<(AtomicityPattern, ResourceId, ExecUnitId, TransId, TransId, TransId)> =
        FxHashSet::default();

    for (res, units) in by_res_unit {
        if units.len() < 2 {
            // Two distinct execution units must share the atomic variable to interleave.
            continue;
        }
        let mut sorted_units: Vec<ExecUnitId> = units.into_iter().collect();
        sorted_units.sort_unstable();

        for victim in sorted_units {
            for &pat in &[
                AtomicityPattern::Av1LoadStoreStore,
                AtomicityPattern::Av2StoreStoreLoad,
                AtomicityPattern::Av3LoadStoreLoad,
            ] {
                if let Some(w) = run_dfa_for_pattern(ctx, &res_trans_events, res, victim, pat, n)
                    && dedup_keys.insert((pat, res, victim, w.op1_trans, w.op2_trans, w.op3_trans))
                {
                    witnesses.push(w);
                }
            }
            if let Some(w) = run_async_await_av_dfa(ctx, &res_trans_events, res, victim, n)
                && dedup_keys.insert((
                    AtomicityPattern::AsyncAwaitInterruption,
                    res,
                    victim,
                    w.op1_trans,
                    w.op2_trans,
                    w.op3_trans,
                ))
            {
                witnesses.push(w);
            }
        }
    }

    witnesses
}

/// 4-stage flat integer DFA (`stage ∈ {0, 1, 2, 3}`): `state_id * 4 + stage`.
/// Tracks `(parent_prod, taken_trans, recorded_op1_trans, recorded_op2_trans, intruder_unit)`
/// with zero heap allocation per state!
fn run_dfa_for_pattern(
    ctx: &EvalContext<'_>,
    events: &[Option<TransEvent>],
    res: ResourceId,
    victim: ExecUnitId,
    pattern: AtomicityPattern,
    num_states: usize,
) -> Option<AtomicityWitness> {
    let (want1, want3) = match pattern {
        AtomicityPattern::Av1LoadStoreStore => (EvKind::Load, EvKind::Store),
        AtomicityPattern::Av2StoreStoreLoad => (EvKind::Store, EvKind::Load),
        AtomicityPattern::Av3LoadStoreLoad => (EvKind::Load, EvKind::Load),
        AtomicityPattern::AsyncAwaitInterruption => unreachable!(),
    };

    // Total product vertices = num_states * 3 (stages 0, 1, 2; hitting stage 3 returns immediately!).
    let total = num_states * 3;
    let mut visited = vec![false; total];
    let mut parent = vec![u32::MAX; total];
    let mut via_trans = vec![TransId(0); total];
    let mut q = VecDeque::new();

    let start_pid = ctx.graph.initial as usize * 3;
    visited[start_pid] = true;
    q.push_back(start_pid);

    while let Some(pid) = q.pop_front() {
        let s = (pid / 3) as u32;
        let stage = pid % 3;

        for (d, tid) in ctx.graph.out_edges(s) {
            let mut next_stage = stage;
            if let Some(ev) = events[tid.index()]
                && ev.res == res
            {
                match stage {
                    0 if ev.unit == victim && ev.kind == want1 => {
                        next_stage = 1;
                    }
                    1 if ev.unit != victim && ev.kind == EvKind::Store => {
                        next_stage = 2;
                    }
                    2 if ev.unit == victim && ev.kind == want3 => {
                        // Accepting transition to stage 3! Reconstruct full trace.
                        let mut steps = reconstruct_steps(pid, &parent, &via_trans, 3);
                        steps.push(TraceStep {
                            from_state: s,
                            trans: tid,
                            to_state: d,
                        });
                        let (op1, op2) = extract_matched_ops(&steps, events, res, victim);
                        let intruder = op2.and_then(|t| events[t.index()].map(|e| e.unit)).unwrap_or(victim);
                        let op1_t = op1.unwrap_or(tid);
                        let op2_t = op2.unwrap_or(tid);
                        return Some(AtomicityWitness {
                            pattern,
                            resource: res,
                            victim_unit: victim,
                            intruder_unit: intruder,
                            op1_trans: op1_t,
                            op2_trans: op2_t,
                            op3_trans: tid,
                            op1_anchor: ctx.net.transitions[op1_t.index()].anchor,
                            op2_anchor: ctx.net.transitions[op2_t.index()].anchor,
                            op3_anchor: ctx.net.transitions[tid.index()].anchor,
                            trace: WitnessTrace::finite(
                                steps,
                                d,
                                format!("{} atomicity violation on {}", pattern.code(), ctx.db.resource(res).map(|r| r.display_name.as_str()).unwrap_or("atomic")),
                            ),
                        });
                    }
                    _ => {}
                }
            }

            let next_pid = d as usize * 3 + next_stage;
            if !visited[next_pid] {
                visited[next_pid] = true;
                parent[next_pid] = pid as u32;
                via_trans[next_pid] = tid;
                q.push_back(next_pid);
            }
        }
    }
    None
}

/// 5-stage DFA for Async cross-`.await` atomicity interruption:
/// stage 0 -> victim op -> stage 1 -> victim SuspendAwait -> stage 2 -> intruder Store -> stage 3 -> victim op -> accept.
fn run_async_await_av_dfa(
    ctx: &EvalContext<'_>,
    events: &[Option<TransEvent>],
    res: ResourceId,
    victim: ExecUnitId,
    num_states: usize,
) -> Option<AtomicityWitness> {
    let is_async = ctx
        .db
        .exec_unit(victim)
        .is_some_and(|u| u.kind == pn_ir::ExecUnitKind::AsyncTask);
    if !is_async {
        return None;
    }

    let total = num_states * 4;
    let mut visited = vec![false; total];
    let mut parent = vec![u32::MAX; total];
    let mut via_trans = vec![TransId(0); total];
    let mut q = VecDeque::new();

    let start_pid = ctx.graph.initial as usize * 4;
    visited[start_pid] = true;
    q.push_back(start_pid);

    while let Some(pid) = q.pop_front() {
        let s = (pid / 4) as u32;
        let stage = pid % 4;

        for (d, tid) in ctx.graph.out_edges(s) {
            let mut next_stage = stage;
            let action = &ctx.net.transitions[tid.index()].action;
            match stage {
                0 => {
                    if let Some(ev) = events[tid.index()]
                        && ev.res == res
                        && ev.unit == victim
                    {
                        next_stage = 1;
                    }
                }
                1 => {
                    if matches!(
                        action,
                        SemanticAction::SuspendAwait { unit }
                            | SemanticAction::TimerWait { unit, .. }
                            if *unit == victim
                    ) {
                        next_stage = 2;
                    }
                }
                2 => {
                    if let Some(ev) = events[tid.index()]
                        && ev.res == res
                        && ev.unit != victim
                        && ev.kind == EvKind::Store
                    {
                        next_stage = 3;
                    }
                }
                3 => {
                    if let Some(ev) = events[tid.index()]
                        && ev.res == res
                        && ev.unit == victim
                    {
                        let mut steps = reconstruct_steps(pid, &parent, &via_trans, 4);
                        steps.push(TraceStep {
                            from_state: s,
                            trans: tid,
                            to_state: d,
                        });
                        let (op1, op2) = extract_matched_ops(&steps, events, res, victim);
                        let intruder = op2.and_then(|t| events[t.index()].map(|e| e.unit)).unwrap_or(victim);
                        let op1_t = op1.unwrap_or(tid);
                        let op2_t = op2.unwrap_or(tid);
                        return Some(AtomicityWitness {
                            pattern: AtomicityPattern::AsyncAwaitInterruption,
                            resource: res,
                            victim_unit: victim,
                            intruder_unit: intruder,
                            op1_trans: op1_t,
                            op2_trans: op2_t,
                            op3_trans: tid,
                            op1_anchor: ctx.net.transitions[op1_t.index()].anchor,
                            op2_anchor: ctx.net.transitions[op2_t.index()].anchor,
                            op3_anchor: ctx.net.transitions[tid.index()].anchor,
                            trace: WitnessTrace::finite(
                                steps,
                                d,
                                "Async .await suspension interleaved intruder atomic write",
                            ),
                        });
                    }
                }
                _ => {}
            }

            let next_pid = d as usize * 4 + next_stage;
            if !visited[next_pid] {
                visited[next_pid] = true;
                parent[next_pid] = pid as u32;
                via_trans[next_pid] = tid;
                q.push_back(next_pid);
            }
        }
    }
    None
}

fn reconstruct_steps(
    mut pid: usize,
    parent: &[u32],
    via_trans: &[TransId],
    stride: usize,
) -> Vec<TraceStep> {
    let mut rev = Vec::new();
    while parent[pid] != u32::MAX {
        let pp = parent[pid] as usize;
        rev.push(TraceStep {
            from_state: (pp / stride) as u32,
            trans: via_trans[pid],
            to_state: (pid / stride) as u32,
        });
        pid = pp;
    }
    rev.reverse();
    rev
}

fn extract_matched_ops(
    steps: &[TraceStep],
    events: &[Option<TransEvent>],
    res: ResourceId,
    victim: ExecUnitId,
) -> (Option<TransId>, Option<TransId>) {
    let mut op1 = None;
    let mut op2 = None;
    for st in steps {
        if let Some(ev) = events[st.trans.index()]
            && ev.res == res
        {
            if op1.is_none() && ev.unit == victim {
                op1 = Some(st.trans);
            } else if op1.is_some() && op2.is_none() && ev.unit != victim && ev.kind == EvKind::Store {
                op2 = Some(st.trans);
            }
        }
    }
    (op1, op2)
}

#[cfg(test)]
mod tests {
    use super::*;
    use pn_engine::{ExploreConfig, explore};
    use pn_ir::{AtomicOrd, DiagnosticDb, NetBuilder, PlaceRoleKind, ResourceKind, SourceAnchorId};

    #[test]
    fn trace_automaton_catches_av1_pattern() {
        let mut db = DiagnosticDb::new();
        let s0 = db.intern("main");
        let s1 = db.intern("worker");
        let u0 = db.add_exec_unit(pn_ir::ExecUnitKind::MainThread, "main".into(), s0, SourceAnchorId::NONE);
        let u1 = db.add_exec_unit(pn_ir::ExecUnitKind::OsThread, "worker".into(), s1, SourceAnchorId::NONE);
        let res = db.add_resource("COUNTER".into(), None, ResourceKind::AtomicCell { default_ord: AtomicOrd::SeqCst }, SourceAnchorId::NONE, 0, 0);

        let mut b = NetBuilder::new();
        let p0_0 = b.add_place("p0_0".into(), PlaceRoleKind::Control(u0), 1, None, SourceAnchorId::NONE);
        let p0_1 = b.add_place("p0_1".into(), PlaceRoleKind::Control(u0), 0, None, SourceAnchorId::NONE);
        let p0_end = b.add_place("p0_end".into(), PlaceRoleKind::FuncEnd(u0), 0, None, SourceAnchorId::NONE);
        let p1_0 = b.add_place("p1_0".into(), PlaceRoleKind::Control(u1), 1, None, SourceAnchorId::NONE);
        let p1_end = b.add_place("p1_end".into(), PlaceRoleKind::FuncEnd(u1), 0, None, SourceAnchorId::NONE);

        let t0_load = b.add_transition("t0_load".into(), Some(u0), SemanticAction::AtomicLoad { unit: u0, res, ord: AtomicOrd::SeqCst }, SourceAnchorId::NONE);
        b.add_input(p0_0, t0_load, 1);
        b.add_output(t0_load, p0_1, 1);

        let t0_store = b.add_transition("t0_store".into(), Some(u0), SemanticAction::AtomicStore { unit: u0, res, ord: AtomicOrd::SeqCst }, SourceAnchorId::NONE);
        b.add_input(p0_1, t0_store, 1);
        b.add_output(t0_store, p0_end, 1);

        let t1_store = b.add_transition("t1_store".into(), Some(u1), SemanticAction::AtomicStore { unit: u1, res, ord: AtomicOrd::SeqCst }, SourceAnchorId::NONE);
        b.add_input(p1_0, t1_store, 1);
        b.add_output(t1_store, p1_end, 1);

        let net = b.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let ctx = EvalContext::new(&net, &db, &graph);
        let found = find_atomicity_violations(&ctx);
        assert!(found.iter().any(|w| w.pattern == AtomicityPattern::Av1LoadStoreStore));
    }
}
