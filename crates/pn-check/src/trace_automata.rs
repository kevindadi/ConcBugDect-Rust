use std::collections::VecDeque;

use pn_ir::{ExecUnitId, PlaceId, PlaceRoleKind, ResourceId, SemanticAction, SourceAnchorId, TransId};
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
    /// Weak-memory message-passing race (missing Release-Acquire synchronization or unflushed StoreBuffer).
    WeakMemoryMessagePassing,
}

impl AtomicityPattern {
    pub fn code(self) -> &'static str {
        match self {
            Self::Av1LoadStoreStore => "AV1",
            Self::Av2StoreStoreLoad => "AV2",
            Self::Av3LoadStoreLoad => "AV3",
            Self::AsyncAwaitInterruption => "AsyncAwaitAV",
            Self::WeakMemoryMessagePassing => "WeakMP",
        }
    }

    pub fn description(self) -> &'static str {
        match self {
            Self::Av1LoadStoreStore => "Load -> Intruder Store -> Store (lost update)",
            Self::Av2StoreStoreLoad => "Store -> Intruder Store -> Load (stale read)",
            Self::Av3LoadStoreLoad => "Load -> Intruder Store -> Load (non-repeatable read)",
            Self::AsyncAwaitInterruption => "Atomic sequence interrupted across .await",
            Self::WeakMemoryMessagePassing => {
                "Weak-memory message-passing race (missing Release-Acquire synchronization)"
            }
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

    for w in run_weak_memory_mp_dfa(ctx, n) {
        if dedup_keys.insert((
            w.pattern,
            w.resource,
            w.victim_unit,
            w.op1_trans,
            w.op2_trans,
            w.op3_trans,
        )) {
            witnesses.push(w);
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
        AtomicityPattern::AsyncAwaitInterruption
        | AtomicityPattern::WeakMemoryMessagePassing => unreachable!(),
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
                        let mut op1 = None;
                        let mut saw_suspend = false;
                        let mut op2 = None;
                        for st in &steps {
                            let act = &ctx.net.transitions[st.trans.index()].action;
                            if let Some(ev) = events[st.trans.index()]
                                && ev.res == res
                            {
                                if op1.is_none() && ev.unit == victim {
                                    op1 = Some(st.trans);
                                } else if saw_suspend
                                    && op2.is_none()
                                    && ev.unit != victim
                                    && ev.kind == EvKind::Store
                                {
                                    op2 = Some(st.trans);
                                }
                            } else if op1.is_some()
                                && matches!(
                                    act,
                                    SemanticAction::SuspendAwait { unit }
                                        | SemanticAction::TimerWait { unit, .. }
                                        if *unit == victim
                                )
                            {
                                saw_suspend = true;
                            }
                        }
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

/// Detect weak-memory Message-Passing (`WeakMP`) races where `producer` writes `data_res` and
/// sets `flag_res`, and `consumer` observes `flag_res` and reads `data_res` without a matching
/// Release-Acquire pair (or while `StoreBuffer(producer, data_res)` remains unflushed).
fn run_weak_memory_mp_dfa(ctx: &EvalContext<'_>, num_states: usize) -> Vec<AtomicityWitness> {
    if num_states == 0 {
        return Vec::new();
    }

    let store_buffer_place: FxHashMap<(ExecUnitId, ResourceId), PlaceId> = ctx
        .net
        .places
        .iter()
        .filter_map(|p| match p.role {
            PlaceRoleKind::StoreBuffer { unit, res } => Some(((unit, res), p.id)),
            _ => None,
        })
        .collect();

    let mut data_writers: FxHashMap<ResourceId, FxHashSet<ExecUnitId>> = FxHashMap::default();
    let mut data_readers: FxHashMap<ResourceId, FxHashSet<ExecUnitId>> = FxHashMap::default();
    let mut atomic_writers: FxHashMap<ResourceId, FxHashSet<ExecUnitId>> = FxHashMap::default();
    let mut atomic_readers: FxHashMap<ResourceId, FxHashSet<ExecUnitId>> = FxHashMap::default();

    for tm in &ctx.net.transitions {
        match &tm.action {
            SemanticAction::AtomicLoad { unit, res, .. } => {
                data_readers.entry(*res).or_default().insert(*unit);
                atomic_readers.entry(*res).or_default().insert(*unit);
            }
            SemanticAction::AtomicStore { unit, res, .. } => {
                data_writers.entry(*res).or_default().insert(*unit);
                atomic_writers.entry(*res).or_default().insert(*unit);
            }
            SemanticAction::AtomicRmw { unit, res, .. } => {
                data_writers.entry(*res).or_default().insert(*unit);
                data_readers.entry(*res).or_default().insert(*unit);
                atomic_writers.entry(*res).or_default().insert(*unit);
                atomic_readers.entry(*res).or_default().insert(*unit);
            }
            SemanticAction::SharedMem(evs) => {
                if let Some(u) = tm.unit {
                    for ev in evs {
                        if ev.is_write {
                            data_writers.entry(ev.res).or_default().insert(u);
                        } else {
                            data_readers.entry(ev.res).or_default().insert(u);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    let mut out = Vec::new();
    let mut data_resources: Vec<ResourceId> = data_writers.keys().copied().collect();
    data_resources.sort_unstable();
    let mut flag_resources: Vec<ResourceId> = atomic_writers.keys().copied().collect();
    flag_resources.sort_unstable();

    for &data_res in &data_resources {
        let Some(dw_units) = data_writers.get(&data_res) else {
            continue;
        };
        let Some(dr_units) = data_readers.get(&data_res) else {
            continue;
        };

        for &flag_res in &flag_resources {
            if flag_res == data_res {
                continue;
            }
            let Some(fw_units) = atomic_writers.get(&flag_res) else {
                continue;
            };
            let Some(fr_units) = atomic_readers.get(&flag_res) else {
                continue;
            };

            let mut producers: Vec<ExecUnitId> =
                dw_units.intersection(fw_units).copied().collect();
            producers.sort_unstable();
            let mut consumers: Vec<ExecUnitId> =
                dr_units.intersection(fr_units).copied().collect();
            consumers.sort_unstable();

            for &producer in &producers {
                for &consumer in &consumers {
                    if consumer == producer {
                        continue;
                    }
                    if let Some(w) = run_single_weak_mp_bfs(
                        ctx,
                        &store_buffer_place,
                        data_res,
                        flag_res,
                        producer,
                        consumer,
                        num_states,
                    ) {
                        out.push(w);
                    }
                }
            }
        }
    }

    out
}

fn trans_writes_resource(tm: &pn_ir::TransMeta, unit: ExecUnitId, res: ResourceId) -> bool {
    match &tm.action {
        SemanticAction::AtomicStore {
            unit: u, res: r, ..
        }
        | SemanticAction::AtomicRmw {
            unit: u, res: r, ..
        } => *u == unit && *r == res,
        SemanticAction::SharedMem(evs) => {
            tm.unit == Some(unit) && evs.iter().any(|ev| ev.res == res && ev.is_write)
        }
        _ => false,
    }
}

fn trans_reads_resource(tm: &pn_ir::TransMeta, unit: ExecUnitId, res: ResourceId) -> bool {
    match &tm.action {
        SemanticAction::AtomicLoad {
            unit: u, res: r, ..
        }
        | SemanticAction::AtomicRmw {
            unit: u, res: r, ..
        } => *u == unit && *r == res,
        SemanticAction::SharedMem(evs) => {
            tm.unit == Some(unit) && evs.iter().any(|ev| ev.res == res && !ev.is_write)
        }
        _ => false,
    }
}

fn run_single_weak_mp_bfs(
    ctx: &EvalContext<'_>,
    store_buffer_place: &FxHashMap<(ExecUnitId, ResourceId), PlaceId>,
    data_res: ResourceId,
    flag_res: ResourceId,
    producer: ExecUnitId,
    consumer: ExecUnitId,
    num_states: usize,
) -> Option<AtomicityWitness> {
    const STRIDE: usize = 5;
    let total = num_states * STRIDE;
    let mut visited = vec![false; total];
    let mut parent = vec![u32::MAX; total];
    let mut via_trans = vec![TransId(0); total];
    let mut q = VecDeque::new();

    let start_pid = ctx.graph.initial as usize * STRIDE;
    visited[start_pid] = true;
    q.push_back(start_pid);

    let sb_place = store_buffer_place.get(&(producer, data_res)).copied();

    while let Some(pid) = q.pop_front() {
        let s = (pid / STRIDE) as u32;
        let stage = pid % STRIDE;

        for (d, tid) in ctx.graph.out_edges(s) {
            let tm = &ctx.net.transitions[tid.index()];
            let mut next_stage = stage;
            match stage {
                0 => {
                    if trans_writes_resource(tm, producer, data_res) {
                        next_stage = 1;
                    }
                }
                1 => {
                    if let SemanticAction::AtomicStore { unit, res, ord }
                    | SemanticAction::AtomicRmw { unit, res, ord } = tm.action
                        && unit == producer
                        && res == flag_res
                    {
                        let sb_unflushed = sb_place.is_some_and(|p| {
                            ctx.graph
                                .state_tokens(d)
                                .get(p.index())
                                .copied()
                                .unwrap_or(0)
                                > 0
                        });
                        if sb_unflushed || !ord.is_release_or_stronger() {
                            next_stage = 2;
                        } else {
                            next_stage = 3;
                        }
                    }
                }
                2 => {
                    if let SemanticAction::AtomicLoad { unit, res, .. }
                    | SemanticAction::AtomicRmw { unit, res, .. } = tm.action
                        && unit == consumer
                        && res == flag_res
                    {
                        next_stage = 4;
                    }
                }
                3 => {
                    if let SemanticAction::AtomicLoad { unit, res, ord }
                    | SemanticAction::AtomicRmw { unit, res, ord } = tm.action
                        && unit == consumer
                        && res == flag_res
                        && !ord.is_acquire_or_stronger()
                    {
                        next_stage = 4;
                    }
                }
                4 => {
                    if trans_reads_resource(tm, consumer, data_res) {
                        let mut steps = reconstruct_steps(pid, &parent, &via_trans, STRIDE);
                        steps.push(TraceStep {
                            from_state: s,
                            trans: tid,
                            to_state: d,
                        });
                        let op1 = steps
                            .iter()
                            .find(|st| {
                                trans_writes_resource(
                                    &ctx.net.transitions[st.trans.index()],
                                    producer,
                                    data_res,
                                )
                            })
                            .map(|st| st.trans)
                            .unwrap_or(tid);
                        let op2 = steps
                            .iter()
                            .find(|st| {
                                matches!(
                                    ctx.net.transitions[st.trans.index()].action,
                                    SemanticAction::AtomicStore { unit, res, .. }
                                        | SemanticAction::AtomicRmw { unit, res, .. }
                                        if unit == producer && res == flag_res
                                )
                            })
                            .map(|st| st.trans)
                            .unwrap_or(tid);
                        let data_name = ctx
                            .db
                            .resource(data_res)
                            .map(|r| r.display_name.as_str())
                            .unwrap_or("data");
                        let flag_name = ctx
                            .db
                            .resource(flag_res)
                            .map(|r| r.display_name.as_str())
                            .unwrap_or("flag");
                        return Some(AtomicityWitness {
                            pattern: AtomicityPattern::WeakMemoryMessagePassing,
                            resource: data_res,
                            victim_unit: consumer,
                            intruder_unit: producer,
                            op1_trans: op1,
                            op2_trans: op2,
                            op3_trans: tid,
                            op1_anchor: ctx.net.transitions[op1.index()].anchor,
                            op2_anchor: ctx.net.transitions[op2.index()].anchor,
                            op3_anchor: ctx.net.transitions[tid.index()].anchor,
                            trace: WitnessTrace::finite(
                                steps,
                                d,
                                format!(
                                    "WeakMP race on `{data_name}` via unsynchronized flag `{flag_name}`"
                                ),
                            ),
                        });
                    }
                }
                _ => {}
            }

            let next_pid = d as usize * STRIDE + next_stage;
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

    #[test]
    fn weak_memory_relaxed_mp_detects_unsynchronized_race() {
        use pn_ir::NetArcKind;

        let build_and_check = |use_release_acquire: bool| {
            let mut db = DiagnosticDb::new();
            let s0 = db.intern("producer");
            let s1 = db.intern("consumer");
            let u0 = db.add_exec_unit(
                pn_ir::ExecUnitKind::OsThread,
                "producer".into(),
                s0,
                SourceAnchorId::NONE,
            );
            let u1 = db.add_exec_unit(
                pn_ir::ExecUnitKind::OsThread,
                "consumer".into(),
                s1,
                SourceAnchorId::NONE,
            );
            let data_res = db.add_resource(
                "DATA".into(),
                None,
                ResourceKind::AtomicCell {
                    default_ord: AtomicOrd::Relaxed,
                },
                SourceAnchorId::NONE,
                0,
                0,
            );
            let flag_res = db.add_resource(
                "READY".into(),
                None,
                ResourceKind::AtomicCell {
                    default_ord: AtomicOrd::Relaxed,
                },
                SourceAnchorId::NONE,
                0,
                0,
            );

            let mut b = NetBuilder::new();
            let p0_0 = b.add_place(
                "p0_0".into(),
                PlaceRoleKind::Control(u0),
                1,
                None,
                SourceAnchorId::NONE,
            );
            let p0_1 = b.add_place(
                "p0_1".into(),
                PlaceRoleKind::Control(u0),
                0,
                None,
                SourceAnchorId::NONE,
            );
            let p0_end = b.add_place(
                "p0_end".into(),
                PlaceRoleKind::FuncEnd(u0),
                0,
                None,
                SourceAnchorId::NONE,
            );
            let p1_0 = b.add_place(
                "p1_0".into(),
                PlaceRoleKind::Control(u1),
                1,
                None,
                SourceAnchorId::NONE,
            );
            let p1_1 = b.add_place(
                "p1_1".into(),
                PlaceRoleKind::Control(u1),
                0,
                None,
                SourceAnchorId::NONE,
            );
            let p1_end = b.add_place(
                "p1_end".into(),
                PlaceRoleKind::FuncEnd(u1),
                0,
                None,
                SourceAnchorId::NONE,
            );
            let sb_p = b.add_place(
                "sb_u0_data".into(),
                PlaceRoleKind::StoreBuffer {
                    unit: u0,
                    res: data_res,
                },
                0,
                Some(1),
                SourceAnchorId::NONE,
            );

            let t_flush = b.add_transition(
                "flush_data".into(),
                Some(u0),
                SemanticAction::AtomicFlush {
                    unit: u0,
                    res: data_res,
                },
                SourceAnchorId::NONE,
            );
            b.add_input(sb_p, t_flush, 1);

            let t_data_store = b.add_transition(
                "p_store_data".into(),
                Some(u0),
                SemanticAction::AtomicStore {
                    unit: u0,
                    res: data_res,
                    ord: AtomicOrd::Relaxed,
                },
                SourceAnchorId::NONE,
            );
            b.add_input(p0_0, t_data_store, 1);
            b.add_arc(sb_p, t_data_store, NetArcKind::Inhibitor(1));
            b.add_output(t_data_store, sb_p, 1);
            b.add_output(t_data_store, p0_1, 1);

            let flag_store_ord = if use_release_acquire {
                AtomicOrd::Release
            } else {
                AtomicOrd::Relaxed
            };
            let t_flag_store = b.add_transition(
                "p_store_flag".into(),
                Some(u0),
                SemanticAction::AtomicStore {
                    unit: u0,
                    res: flag_res,
                    ord: flag_store_ord,
                },
                SourceAnchorId::NONE,
            );
            b.add_input(p0_1, t_flag_store, 1);
            if use_release_acquire {
                b.add_arc(sb_p, t_flag_store, NetArcKind::Inhibitor(1));
            }
            b.add_output(t_flag_store, p0_end, 1);

            let flag_load_ord = if use_release_acquire {
                AtomicOrd::Acquire
            } else {
                AtomicOrd::Relaxed
            };
            let t_flag_load = b.add_transition(
                "c_load_flag".into(),
                Some(u1),
                SemanticAction::AtomicLoad {
                    unit: u1,
                    res: flag_res,
                    ord: flag_load_ord,
                },
                SourceAnchorId::NONE,
            );
            b.add_input(p1_0, t_flag_load, 1);
            b.add_output(t_flag_load, p1_1, 1);

            let t_data_load = b.add_transition(
                "c_load_data".into(),
                Some(u1),
                SemanticAction::AtomicLoad {
                    unit: u1,
                    res: data_res,
                    ord: AtomicOrd::Relaxed,
                },
                SourceAnchorId::NONE,
            );
            b.add_input(p1_1, t_data_load, 1);
            b.add_output(t_data_load, p1_end, 1);

            let net = b.build();
            let graph = explore(&net, &ExploreConfig::default(), &[]);
            let ctx = EvalContext::new(&net, &db, &graph);
            find_atomicity_violations(&ctx)
                .into_iter()
                .any(|w| w.pattern == AtomicityPattern::WeakMemoryMessagePassing)
        };

        assert!(
            build_and_check(false),
            "Relaxed message passing with StoreBuffer must report WeakMP race"
        );
        assert!(
            !build_and_check(true),
            "Release-Acquire synchronized message passing must clear StoreBuffer and report no WeakMP race"
        );
    }
}
