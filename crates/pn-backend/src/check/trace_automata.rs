//! Parametric trace-automaton detectors for atomicity and message-passing hazards (`PN020`).
//!
//! # Detected Patterns (SC-Interleaving Trace DFAs)
//! - **AV1 (`Read -> Intruder Write -> Write`)**: Check-then-act / lost-update pattern.
//! - **AV2 (`Write -> Intruder Write -> Read`)**: Stale read after own write.
//! - **AV3 (`Read -> Intruder Write -> Read`)**: Non-repeatable read.
//! - **AsyncAwaitAV**: Victim atomic access interrupted across `.await` / timer suspension
//!   by an intruder atomic write.
//! - **WeakMP**: Message-passing ordering hazard on SC traces where a producer writes `data`
//!   and sets `flag` and a consumer observes `flag` and reads `data` without a Release-Acquire
//!   or happens-before synchronization pair (Mutex, RwLock, Channel, Notify, Barrier, Spawn/Join).
//!
//! # Soundness & Precision Notes
//! - `SemanticAction::AtomicRmw` is classified as [`EvKind::Rmw`], satisfying both Read and
//!   Write access roles (`is_read()` and `is_write()`).
//! - In read-initiated patterns (`AV1`, `AV3`), if the victim completes its own `Store`/`Rmw`
//!   at stage 1 before any intruder writes, stage 1 resets back to stage 0 so completed atomic
//!   pairs never falsely pair with a later unrelated operation.

use std::collections::VecDeque;

use crate::ir::{ExecUnitId, ResourceId, SemanticAction, SourceAnchorId, TransId};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::check::ast::{TraceStep, WitnessTrace};
use crate::check::eval_ctx::EvalContext;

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
    /// Message-passing ordering hazard under SC interleaving (missing Release-Acquire synchronization).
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
    /// Atomic read-modify-write (`fetch_add`, `swap`, `compare_exchange`): acts as both Read and Write.
    Rmw,
}

impl EvKind {
    #[inline]
    fn is_read(self) -> bool {
        matches!(self, Self::Load | Self::Rmw)
    }

    #[inline]
    fn is_write(self) -> bool {
        matches!(self, Self::Store | Self::Rmw)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AccessReq {
    Read,
    Write,
}

impl AccessReq {
    #[inline]
    fn matches(self, kind: EvKind) -> bool {
        match self {
            Self::Read => kind.is_read(),
            Self::Write => kind.is_write(),
        }
    }
}

#[derive(Debug, Clone, Copy)]
struct TransEvent {
    unit: ExecUnitId,
    res: ResourceId,
    kind: EvKind,
}

fn extract_atomic_event(net: &crate::ir::CompiledNet, tid: TransId) -> Option<TransEvent> {
    match *net.trans_action(tid) {
        SemanticAction::AtomicLoad { unit, res, .. } => Some(TransEvent {
            unit,
            res,
            kind: EvKind::Load,
        }),
        SemanticAction::AtomicStore { unit, res, .. } => Some(TransEvent {
            unit,
            res,
            kind: EvKind::Store,
        }),
        SemanticAction::AtomicRmw { unit, res, .. } => Some(TransEvent {
            unit,
            res,
            kind: EvKind::Rmw,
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
    let mut res_trans_events: Vec<Option<TransEvent>> =
        Vec::with_capacity(ctx.net.num_transitions());
    for tm in ctx.net.transitions() {
        let ev = extract_atomic_event(ctx.net, TransId(tm.id.index() as u32));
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
        AtomicityPattern::Av1LoadStoreStore => (AccessReq::Read, AccessReq::Write),
        AtomicityPattern::Av2StoreStoreLoad => (AccessReq::Write, AccessReq::Read),
        AtomicityPattern::Av3LoadStoreLoad => (AccessReq::Read, AccessReq::Read),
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
                    0 if ev.unit == victim && want1.matches(ev.kind) => {
                        next_stage = 1;
                    }
                    1 if ev.unit != victim && ev.kind.is_write() => {
                        next_stage = 2;
                    }
                    // If the victim completes its own Store/Rmw before any intruder runs,
                    // reset stage 1 back to stage 0 for read-initiated patterns (AV1/AV3)
                    // so completed operations never falsely pair with a later access.
                    1 if ev.unit == victim && ev.kind.is_write() && want1 == AccessReq::Read => {
                        next_stage = 0;
                    }
                    2 if ev.unit == victim && want3.matches(ev.kind) => {
                        // Accepting transition to stage 3! Reconstruct full trace.
                        let mut steps = reconstruct_steps(pid, &parent, &via_trans, 3);
                        steps.push(TraceStep {
                            from_state: s,
                            trans: tid,
                            to_state: d,
                        });
                        let (op1, op2) = extract_matched_ops(&steps, events, res, victim, want1);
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
                            op1_anchor: ctx.net.trans_anchor(op1_t),
                            op2_anchor: ctx.net.trans_anchor(op2_t),
                            op3_anchor: ctx.net.trans_anchor(tid),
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
        .is_some_and(|u| u.kind == crate::ir::ExecUnitKind::AsyncTask);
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
            let action = ctx.net.trans_action(tid);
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
                        && ev.kind.is_write()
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
                            let act = ctx.net.trans_action(st.trans);
                            if let Some(ev) = events[st.trans.index()]
                                && ev.res == res
                            {
                                if op1.is_none() && ev.unit == victim {
                                    op1 = Some(st.trans);
                                } else if saw_suspend
                                    && op2.is_none()
                                    && ev.unit != victim
                                    && ev.kind.is_write()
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
                            op1_anchor: ctx.net.trans_anchor(op1_t),
                            op2_anchor: ctx.net.trans_anchor(op2_t),
                            op3_anchor: ctx.net.trans_anchor(tid),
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
    want1: AccessReq,
) -> (Option<TransId>, Option<TransId>) {
    let mut stage = 0u8;
    let mut op1 = None;
    let mut op2 = None;
    for st in steps {
        if let Some(ev) = events[st.trans.index()]
            && ev.res == res
        {
            match stage {
                0 if ev.unit == victim && want1.matches(ev.kind) => {
                    op1 = Some(st.trans);
                    stage = 1;
                }
                1 if ev.unit != victim && ev.kind.is_write() => {
                    op2 = Some(st.trans);
                    stage = 2;
                }
                1 if ev.unit == victim && ev.kind.is_write() && want1 == AccessReq::Read => {
                    op1 = None;
                    stage = 0;
                }
                1 if ev.unit == victim && ev.kind.is_write() && want1 == AccessReq::Write => {
                    op1 = Some(st.trans);
                }
                _ => {}
            }
        }
    }
    (op1, op2)
}

/// Detect weak-memory Message-Passing (`WeakMP`) races where `producer` writes `data_res` and
/// sets `flag_res`, and `consumer` observes `flag_res` and reads `data_res` without a matching
/// Release-Acquire pair.
fn run_weak_memory_mp_dfa(ctx: &EvalContext<'_>, num_states: usize) -> Vec<AtomicityWitness> {
    if num_states == 0 {
        return Vec::new();
    }

    let mut data_writers: FxHashMap<ResourceId, FxHashSet<ExecUnitId>> = FxHashMap::default();
    let mut data_readers: FxHashMap<ResourceId, FxHashSet<ExecUnitId>> = FxHashMap::default();
    let mut atomic_writers: FxHashMap<ResourceId, FxHashSet<ExecUnitId>> = FxHashMap::default();
    let mut atomic_readers: FxHashMap<ResourceId, FxHashSet<ExecUnitId>> = FxHashMap::default();

    for tm in ctx.net.transitions() {
        match &tm.label.action {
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
                if let Some(u) = tm.label.unit {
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

fn trans_writes_resource(tm: &crate::ir::TransLabel, unit: ExecUnitId, res: ResourceId) -> bool {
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

fn trans_reads_resource(tm: &crate::ir::TransLabel, unit: ExecUnitId, res: ResourceId) -> bool {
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum SyncChannelKey {
    /// Exclusive/ordered synchronization on `ResourceId` (Mutex, binary Semaphore,
    /// RwLock write-release, Channel send/close->recv, Condvar/Notify notify->wake,
    /// Barrier arrive->wake, or Release/Acquire atomic).
    Ordered(ResourceId),
    /// RwLock read-release -> write-acquire synchronization (two concurrent readers
    /// do NOT synchronize with each other, whereas a reader releasing before a writer
    /// acquires DOES establish happens-before).
    RwLockReaderToWriter(ResourceId),
}

fn producer_release_sync_key(
    ctx: &EvalContext<'_>,
    tm: &crate::ir::TransLabel,
    producer: ExecUnitId,
) -> Option<SyncChannelKey> {
    match tm.action {
        SemanticAction::Release {
            unit,
            res,
            is_write,
            ..
        } if unit == producer => match ctx.db.resource(res).map(|r| &r.kind) {
            Some(crate::ir::ResourceKind::SyncMutex | crate::ir::ResourceKind::AsyncMutex) => {
                Some(SyncChannelKey::Ordered(res))
            }
            Some(crate::ir::ResourceKind::SyncRwLock { .. } | crate::ir::ResourceKind::AsyncRwLock { .. }) => {
                if is_write {
                    Some(SyncChannelKey::Ordered(res))
                } else {
                    Some(SyncChannelKey::RwLockReaderToWriter(res))
                }
            }
            Some(crate::ir::ResourceKind::Semaphore { permits }) if *permits <= 1 => {
                Some(SyncChannelKey::Ordered(res))
            }
            _ => None,
        },
        SemanticAction::ChannelSend { unit, res } | SemanticAction::ChannelClose { unit, res }
            if unit == producer =>
        {
            Some(SyncChannelKey::Ordered(res))
        }
        SemanticAction::Notify { unit, res, .. } | SemanticAction::BarrierArrive { unit, res }
            if unit == producer =>
        {
            Some(SyncChannelKey::Ordered(res))
        }
        SemanticAction::AtomicStore { unit, res, ord }
        | SemanticAction::AtomicRmw { unit, res, ord }
            if unit == producer && ord.is_release_or_stronger() =>
        {
            Some(SyncChannelKey::Ordered(res))
        }
        _ => None,
    }
}

fn consumer_acquire_sync_keys(
    ctx: &EvalContext<'_>,
    tm: &crate::ir::TransLabel,
    consumer: ExecUnitId,
) -> [Option<SyncChannelKey>; 2] {
    match tm.action {
        SemanticAction::AcquireEnter {
            unit,
            res,
            is_write,
        } if unit == consumer => match ctx.db.resource(res).map(|r| &r.kind) {
            Some(crate::ir::ResourceKind::SyncMutex | crate::ir::ResourceKind::AsyncMutex) => {
                [Some(SyncChannelKey::Ordered(res)), None]
            }
            Some(crate::ir::ResourceKind::SyncRwLock { .. } | crate::ir::ResourceKind::AsyncRwLock { .. }) => {
                if is_write {
                    [
                        Some(SyncChannelKey::Ordered(res)),
                        Some(SyncChannelKey::RwLockReaderToWriter(res)),
                    ]
                } else {
                    [Some(SyncChannelKey::Ordered(res)), None]
                }
            }
            Some(crate::ir::ResourceKind::Semaphore { permits }) if *permits <= 1 => {
                [Some(SyncChannelKey::Ordered(res)), None]
            }
            _ => [None, None],
        },
        SemanticAction::ChannelRecv { unit, res } | SemanticAction::WaitWake { unit, res }
            if unit == consumer =>
        {
            [Some(SyncChannelKey::Ordered(res)), None]
        }
        SemanticAction::AtomicLoad { unit, res, ord }
        | SemanticAction::AtomicRmw { unit, res, ord }
            if unit == consumer && ord.is_acquire_or_stronger() =>
        {
            [Some(SyncChannelKey::Ordered(res)), None]
        }
        _ => [None, None],
    }
}

fn run_single_weak_mp_bfs(
    ctx: &EvalContext<'_>,
    data_res: ResourceId,
    flag_res: ResourceId,
    producer: ExecUnitId,
    consumer: ExecUnitId,
    num_states: usize,
) -> Option<AtomicityWitness> {
    const STRIDE: usize = 5;
    const MAX_MASKS_PER_STATE_STAGE: usize = 16;

    // Collect shared happens-before sync channels where `producer` has a release-side
    // transition and `consumer` has a matching acquire-side transition (up to 64 channels).
    let mut prod_keys: FxHashSet<SyncChannelKey> = FxHashSet::default();
    let mut cons_keys: FxHashSet<SyncChannelKey> = FxHashSet::default();
    for tm in ctx.net.transitions() {
        if let Some(k) = producer_release_sync_key(ctx, &tm.label, producer) {
            prod_keys.insert(k);
        }
        for k in consumer_acquire_sync_keys(ctx, &tm.label, consumer).into_iter().flatten() {
            cons_keys.insert(k);
        }
    }
    let mut key_to_bit: FxHashMap<SyncChannelKey, u64> = FxHashMap::default();
    for k in prod_keys.intersection(&cons_keys) {
        let idx = key_to_bit.len();
        if idx >= 64 {
            break;
        }
        key_to_bit.insert(*k, 1u64 << idx);
    }

    // Precompute per-transition release/acquire bitmasks for O(1) lookup inside BFS.
    let n_trans = ctx.net.num_transitions();
    let mut prod_rel_bits = vec![0u64; n_trans];
    let mut cons_acq_bits = vec![0u64; n_trans];
    let mut direct_hb = vec![false; n_trans];
    for tm in ctx.net.transitions() {
        let ti = tm.id.index();
        if let Some(k) = producer_release_sync_key(ctx, &tm.label, producer)
            && let Some(&bit) = key_to_bit.get(&k)
        {
            prod_rel_bits[ti] |= bit;
        }
        for k in consumer_acquire_sync_keys(ctx, &tm.label, consumer).into_iter().flatten() {
            if let Some(&bit) = key_to_bit.get(&k) {
                cons_acq_bits[ti] |= bit;
            }
        }
        match tm.label.action {
            SemanticAction::Spawn { parent, child }
                if parent == producer && child == consumer =>
            {
                direct_hb[ti] = true;
            }
            SemanticAction::Join { waiter, target }
                if waiter == consumer && target == Some(producer) =>
            {
                direct_hb[ti] = true;
            }
            _ => {}
        }
    }

    struct WeakMpNode {
        state: u32,
        stage: u8,
        released_mask: u64,
        parent: u32,
        via_trans: TransId,
        op1_trans: Option<TransId>,
        op2_trans: Option<TransId>,
    }

    // Per-(state, stage) subsumption buckets: if `old_mask` is a subset of `new_mask`
    // (`(old_mask & new_mask) == old_mask`), then every unpruned suffix from `new_mask`
    // is already explored from `old_mask`, so `new_mask` can be skipped soundly.
    let mut seen_masks: Vec<smallvec::SmallVec<[u64; 4]>> =
        vec![smallvec::SmallVec::new(); num_states * STRIDE];
    let mut nodes: Vec<WeakMpNode> = Vec::new();
    let mut q: VecDeque<usize> = VecDeque::new();

    let init = ctx.graph.initial;
    seen_masks[init as usize * STRIDE].push(0);
    nodes.push(WeakMpNode {
        state: init,
        stage: 0,
        released_mask: 0,
        parent: u32::MAX,
        via_trans: TransId(0),
        op1_trans: None,
        op2_trans: None,
    });
    q.push_back(0);

    let enqueue = |nodes: &mut Vec<WeakMpNode>,
                       q: &mut VecDeque<usize>,
                       seen_masks: &mut [smallvec::SmallVec<[u64; 4]>],
                       next: WeakMpNode| {
        let bucket = &mut seen_masks[next.state as usize * STRIDE + next.stage as usize];
        if bucket.iter().any(|&old| (old & next.released_mask) == old) {
            return;
        }
        if bucket.len() >= MAX_MASKS_PER_STATE_STAGE {
            return;
        }
        bucket.push(next.released_mask);
        let idx = nodes.len();
        nodes.push(next);
        q.push_back(idx);
    };

    while let Some(node_idx) = q.pop_front() {
        let s = nodes[node_idx].state;
        let stage = nodes[node_idx].stage;
        let cur_mask = nodes[node_idx].released_mask;
        let cur_op1 = nodes[node_idx].op1_trans;
        let cur_op2 = nodes[node_idx].op2_trans;

        for (d, tid) in ctx.graph.out_edges(s) {
            let ti = tid.index();
            let tm = &ctx.net.transitions()[ti].label;

            if stage == 0 {
                // Always keep exploring stage 0 so an earlier synchronized write to
                // `data_res` does not hide a later unsynchronized write.
                enqueue(
                    &mut nodes,
                    &mut q,
                    &mut seen_masks,
                    WeakMpNode {
                        state: d,
                        stage: 0,
                        released_mask: 0,
                        parent: node_idx as u32,
                        via_trans: tid,
                        op1_trans: None,
                        op2_trans: None,
                    },
                );
                if trans_writes_resource(tm, producer, data_res) {
                    enqueue(
                        &mut nodes,
                        &mut q,
                        &mut seen_masks,
                        WeakMpNode {
                            state: d,
                            stage: 1,
                            released_mask: 0,
                            parent: node_idx as u32,
                            via_trans: tid,
                            op1_trans: Some(tid),
                            op2_trans: None,
                        },
                    );
                }
                continue;
            }

            // Once `producer` has written `data_res` (`stage >= 1`), any happens-before
            // synchronization from `producer` to `consumer` orders `op1` before any
            // subsequent read of `data_res` by `consumer`, so prune this branch.
            if direct_hb[ti] || (cons_acq_bits[ti] & cur_mask) != 0 {
                continue;
            }
            let next_mask = cur_mask | prod_rel_bits[ti];

            match stage {
                1 => {
                    if let SemanticAction::AtomicStore { unit, res, ord }
                    | SemanticAction::AtomicRmw { unit, res, ord } = tm.action
                        && unit == producer
                        && res == flag_res
                    {
                        if !ord.is_release_or_stronger() {
                            enqueue(
                                &mut nodes,
                                &mut q,
                                &mut seen_masks,
                                WeakMpNode {
                                    state: d,
                                    stage: 2,
                                    released_mask: next_mask,
                                    parent: node_idx as u32,
                                    via_trans: tid,
                                    op1_trans: cur_op1,
                                    op2_trans: Some(tid),
                                },
                            );
                        } else {
                            // Advance to stage 3 (requires non-Acquire consumer load on `flag_res`)
                            // while also retaining stage 1 in case another flag store follows.
                            enqueue(
                                &mut nodes,
                                &mut q,
                                &mut seen_masks,
                                WeakMpNode {
                                    state: d,
                                    stage: 3,
                                    released_mask: next_mask,
                                    parent: node_idx as u32,
                                    via_trans: tid,
                                    op1_trans: cur_op1,
                                    op2_trans: Some(tid),
                                },
                            );
                            enqueue(
                                &mut nodes,
                                &mut q,
                                &mut seen_masks,
                                WeakMpNode {
                                    state: d,
                                    stage: 1,
                                    released_mask: next_mask,
                                    parent: node_idx as u32,
                                    via_trans: tid,
                                    op1_trans: cur_op1,
                                    op2_trans: cur_op2,
                                },
                            );
                        }
                    } else {
                        enqueue(
                            &mut nodes,
                            &mut q,
                            &mut seen_masks,
                            WeakMpNode {
                                state: d,
                                stage: 1,
                                released_mask: next_mask,
                                parent: node_idx as u32,
                                via_trans: tid,
                                op1_trans: cur_op1,
                                op2_trans: cur_op2,
                            },
                        );
                    }
                }
                2 => {
                    let next_stage = if matches!(
                        tm.action,
                        SemanticAction::AtomicLoad { unit, res, .. }
                            | SemanticAction::AtomicRmw { unit, res, .. }
                            if unit == consumer && res == flag_res
                    ) {
                        4
                    } else {
                        2
                    };
                    enqueue(
                        &mut nodes,
                        &mut q,
                        &mut seen_masks,
                        WeakMpNode {
                            state: d,
                            stage: next_stage,
                            released_mask: next_mask,
                            parent: node_idx as u32,
                            via_trans: tid,
                            op1_trans: cur_op1,
                            op2_trans: cur_op2,
                        },
                    );
                }
                3 => {
                    let next_stage = if let SemanticAction::AtomicLoad { unit, res, ord }
                    | SemanticAction::AtomicRmw { unit, res, ord } = tm.action
                        && unit == consumer
                        && res == flag_res
                        && !ord.is_acquire_or_stronger()
                    {
                        4
                    } else {
                        3
                    };
                    enqueue(
                        &mut nodes,
                        &mut q,
                        &mut seen_masks,
                        WeakMpNode {
                            state: d,
                            stage: next_stage,
                            released_mask: next_mask,
                            parent: node_idx as u32,
                            via_trans: tid,
                            op1_trans: cur_op1,
                            op2_trans: cur_op2,
                        },
                    );
                }
                4 => {
                    if trans_reads_resource(tm, consumer, data_res) {
                        let mut steps = Vec::new();
                        let mut walk = node_idx;
                        while nodes[walk].parent != u32::MAX {
                            let p = nodes[walk].parent as usize;
                            steps.push(TraceStep {
                                from_state: nodes[p].state,
                                trans: nodes[walk].via_trans,
                                to_state: nodes[walk].state,
                            });
                            walk = p;
                        }
                        steps.reverse();
                        steps.push(TraceStep {
                            from_state: s,
                            trans: tid,
                            to_state: d,
                        });
                        let op1 = cur_op1.unwrap_or(tid);
                        let op2 = cur_op2.unwrap_or(tid);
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
                            op1_anchor: ctx.net.trans_anchor(op1),
                            op2_anchor: ctx.net.trans_anchor(op2),
                            op3_anchor: ctx.net.trans_anchor(tid),
                            trace: WitnessTrace::finite(
                                steps,
                                d,
                                format!(
                                    "WeakMP race on `{data_name}` via unsynchronized flag `{flag_name}`"
                                ),
                            ),
                        });
                    }
                    enqueue(
                        &mut nodes,
                        &mut q,
                        &mut seen_masks,
                        WeakMpNode {
                            state: d,
                            stage: 4,
                            released_mask: next_mask,
                            parent: node_idx as u32,
                            via_trans: tid,
                            op1_trans: cur_op1,
                            op2_trans: cur_op2,
                        },
                    );
                }
                _ => {}
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::{ExploreConfig, explore};
    use crate::ir::{AtomicOrd, DiagnosticDb, NetBuilder, PlaceRoleKind, ResourceKind, SourceAnchorId};

    #[test]
    fn trace_automaton_catches_av1_pattern() {
        let mut db = DiagnosticDb::new();
        let s0 = db.intern("main");
        let s1 = db.intern("worker");
        let u0 = db.add_exec_unit(crate::ir::ExecUnitKind::MainThread, "main".into(), s0, SourceAnchorId::NONE);
        let u1 = db.add_exec_unit(crate::ir::ExecUnitKind::OsThread, "worker".into(), s1, SourceAnchorId::NONE);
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
        let build_and_check = |use_release_acquire: bool| {
            let mut db = DiagnosticDb::new();
            let s0 = db.intern("producer");
            let s1 = db.intern("consumer");
            let u0 = db.add_exec_unit(
                crate::ir::ExecUnitKind::OsThread,
                "producer".into(),
                s0,
                SourceAnchorId::NONE,
            );
            let u1 = db.add_exec_unit(
                crate::ir::ExecUnitKind::OsThread,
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
            "Relaxed message passing must report WeakMP ordering hazard"
        );
        assert!(
            !build_and_check(true),
            "Release-Acquire synchronized message passing must report no WeakMP hazard"
        );
    }

    #[test]
    fn weak_memory_mp_synchronized_by_mutex_channel_or_join_reports_no_race() {
        #[derive(Clone, Copy)]
        enum SyncMode {
            SharedMutex,
            DisjointMutexes,
            Channel,
            ThreadJoin,
        }

        let run_case = |mode: SyncMode| -> bool {
            let mut db = DiagnosticDb::new();
            let s0 = db.intern("producer");
            let s1 = db.intern("consumer");
            let u0 = db.add_exec_unit(crate::ir::ExecUnitKind::OsThread, "producer".into(), s0, SourceAnchorId::NONE);
            let u1 = db.add_exec_unit(crate::ir::ExecUnitKind::OsThread, "consumer".into(), s1, SourceAnchorId::NONE);
            let data_res = db.add_resource("DATA".into(), None, ResourceKind::AtomicCell { default_ord: AtomicOrd::Relaxed }, SourceAnchorId::NONE, 0, 0);
            let flag_res = db.add_resource("READY".into(), None, ResourceKind::AtomicCell { default_ord: AtomicOrd::Relaxed }, SourceAnchorId::NONE, 0, 0);
            let m1 = db.add_resource("M1".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);
            let m2 = db.add_resource("M2".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);
            let ch = db.add_resource("CH".into(), None, ResourceKind::ChannelUnbounded, SourceAnchorId::NONE, 0, 16);

            let mut b = NetBuilder::new();
            let p0_0 = b.add_place("p0_0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
            let p0_1 = b.add_place("p0_1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
            let p0_2 = b.add_place("p0_2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
            let p0_3 = b.add_place("p0_3".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
            let p0_end = b.add_place("p0_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);

            let p1_0 = b.add_place("p1_0".into(), PlaceRoleKind::Control(u1), 1, Some(1), SourceAnchorId::NONE);
            let p1_1 = b.add_place("p1_1".into(), PlaceRoleKind::Control(u1), 0, Some(1), SourceAnchorId::NONE);
            let p1_2 = b.add_place("p1_2".into(), PlaceRoleKind::Control(u1), 0, Some(1), SourceAnchorId::NONE);
            let p1_3 = b.add_place("p1_3".into(), PlaceRoleKind::Control(u1), 0, Some(1), SourceAnchorId::NONE);
            let p1_end = b.add_place("p1_end".into(), PlaceRoleKind::FuncEnd(u1), 0, Some(1), SourceAnchorId::NONE);

            let pm1 = b.add_place("pm1".into(), PlaceRoleKind::ResourcePool(m1), 1, Some(1), SourceAnchorId::NONE);
            let pm2 = b.add_place("pm2".into(), PlaceRoleKind::ResourcePool(m2), 1, Some(1), SourceAnchorId::NONE);
            let pch = b.add_place("pch".into(), PlaceRoleKind::ResourcePool(ch), 0, Some(16), SourceAnchorId::NONE);

            match mode {
                SyncMode::SharedMutex | SyncMode::DisjointMutexes => {
                    let (c_res, c_pool) = match mode {
                        SyncMode::SharedMutex => (m1, pm1),
                        SyncMode::DisjointMutexes => (m2, pm2),
                        _ => unreachable!(),
                    };
                    // Producer: lock(m1) -> data.store(Relaxed) -> flag.store(Relaxed) -> unlock(m1)
                    let t_p_acq = b.add_transition("p_acq".into(), Some(u0), SemanticAction::AcquireEnter { unit: u0, res: m1, is_write: true }, SourceAnchorId::NONE);
                    b.add_input(p0_0, t_p_acq, 1);
                    b.add_input(pm1, t_p_acq, 1);
                    b.add_output(t_p_acq, p0_1, 1);

                    let t_p_data = b.add_transition("p_data".into(), Some(u0), SemanticAction::AtomicStore { unit: u0, res: data_res, ord: AtomicOrd::Relaxed }, SourceAnchorId::NONE);
                    b.add_input(p0_1, t_p_data, 1);
                    b.add_output(t_p_data, p0_2, 1);

                    let t_p_flag = b.add_transition("p_flag".into(), Some(u0), SemanticAction::AtomicStore { unit: u0, res: flag_res, ord: AtomicOrd::Relaxed }, SourceAnchorId::NONE);
                    b.add_input(p0_2, t_p_flag, 1);
                    b.add_output(t_p_flag, p0_3, 1);

                    let t_p_rel = b.add_transition("p_rel".into(), Some(u0), SemanticAction::Release { unit: u0, res: m1, is_write: true, is_cleanup: false }, SourceAnchorId::NONE);
                    b.add_input(p0_3, t_p_rel, 1);
                    b.add_output(t_p_rel, pm1, 1);
                    b.add_output(t_p_rel, p0_end, 1);

                    // Consumer: lock(c_res) -> flag.load(Relaxed) -> data.load(Relaxed) -> unlock(c_res)
                    let t_c_acq = b.add_transition("c_acq".into(), Some(u1), SemanticAction::AcquireEnter { unit: u1, res: c_res, is_write: true }, SourceAnchorId::NONE);
                    b.add_input(p1_0, t_c_acq, 1);
                    b.add_input(c_pool, t_c_acq, 1);
                    b.add_output(t_c_acq, p1_1, 1);

                    let t_c_flag = b.add_transition("c_flag".into(), Some(u1), SemanticAction::AtomicLoad { unit: u1, res: flag_res, ord: AtomicOrd::Relaxed }, SourceAnchorId::NONE);
                    b.add_input(p1_1, t_c_flag, 1);
                    b.add_output(t_c_flag, p1_2, 1);

                    let t_c_data = b.add_transition("c_data".into(), Some(u1), SemanticAction::AtomicLoad { unit: u1, res: data_res, ord: AtomicOrd::Relaxed }, SourceAnchorId::NONE);
                    b.add_input(p1_2, t_c_data, 1);
                    b.add_output(t_c_data, p1_3, 1);

                    let t_c_rel = b.add_transition("c_rel".into(), Some(u1), SemanticAction::Release { unit: u1, res: c_res, is_write: true, is_cleanup: false }, SourceAnchorId::NONE);
                    b.add_input(p1_3, t_c_rel, 1);
                    b.add_output(t_c_rel, c_pool, 1);
                    b.add_output(t_c_rel, p1_end, 1);
                }
                SyncMode::Channel => {
                    let t_p_data = b.add_transition("p_data".into(), Some(u0), SemanticAction::AtomicStore { unit: u0, res: data_res, ord: AtomicOrd::Relaxed }, SourceAnchorId::NONE);
                    b.add_input(p0_0, t_p_data, 1);
                    b.add_output(t_p_data, p0_1, 1);

                    let t_p_flag = b.add_transition("p_flag".into(), Some(u0), SemanticAction::AtomicStore { unit: u0, res: flag_res, ord: AtomicOrd::Relaxed }, SourceAnchorId::NONE);
                    b.add_input(p0_1, t_p_flag, 1);
                    b.add_output(t_p_flag, p0_2, 1);

                    let t_p_send = b.add_transition("p_send".into(), Some(u0), SemanticAction::ChannelSend { unit: u0, res: ch }, SourceAnchorId::NONE);
                    b.add_input(p0_2, t_p_send, 1);
                    b.add_output(t_p_send, pch, 1);
                    b.add_output(t_p_send, p0_end, 1);

                    let t_c_recv = b.add_transition("c_recv".into(), Some(u1), SemanticAction::ChannelRecv { unit: u1, res: ch }, SourceAnchorId::NONE);
                    b.add_input(p1_0, t_c_recv, 1);
                    b.add_input(pch, t_c_recv, 1);
                    b.add_output(t_c_recv, p1_1, 1);

                    let t_c_flag = b.add_transition("c_flag".into(), Some(u1), SemanticAction::AtomicLoad { unit: u1, res: flag_res, ord: AtomicOrd::Relaxed }, SourceAnchorId::NONE);
                    b.add_input(p1_1, t_c_flag, 1);
                    b.add_output(t_c_flag, p1_2, 1);

                    let t_c_data = b.add_transition("c_data".into(), Some(u1), SemanticAction::AtomicLoad { unit: u1, res: data_res, ord: AtomicOrd::Relaxed }, SourceAnchorId::NONE);
                    b.add_input(p1_2, t_c_data, 1);
                    b.add_output(t_c_data, p1_end, 1);
                }
                SyncMode::ThreadJoin => {
                    let t_p_data = b.add_transition("p_data".into(), Some(u0), SemanticAction::AtomicStore { unit: u0, res: data_res, ord: AtomicOrd::Relaxed }, SourceAnchorId::NONE);
                    b.add_input(p0_0, t_p_data, 1);
                    b.add_output(t_p_data, p0_1, 1);

                    let t_p_flag = b.add_transition("p_flag".into(), Some(u0), SemanticAction::AtomicStore { unit: u0, res: flag_res, ord: AtomicOrd::Relaxed }, SourceAnchorId::NONE);
                    b.add_input(p0_1, t_p_flag, 1);
                    b.add_output(t_p_flag, p0_end, 1);

                    let t_c_join = b.add_transition("c_join".into(), Some(u1), SemanticAction::Join { waiter: u1, target: Some(u0) }, SourceAnchorId::NONE);
                    b.add_input(p1_0, t_c_join, 1);
                    b.add_input(p0_end, t_c_join, 1);
                    b.add_output(t_c_join, p1_1, 1);

                    let t_c_flag = b.add_transition("c_flag".into(), Some(u1), SemanticAction::AtomicLoad { unit: u1, res: flag_res, ord: AtomicOrd::Relaxed }, SourceAnchorId::NONE);
                    b.add_input(p1_1, t_c_flag, 1);
                    b.add_output(t_c_flag, p1_2, 1);

                    let t_c_data = b.add_transition("c_data".into(), Some(u1), SemanticAction::AtomicLoad { unit: u1, res: data_res, ord: AtomicOrd::Relaxed }, SourceAnchorId::NONE);
                    b.add_input(p1_2, t_c_data, 1);
                    b.add_output(t_c_data, p1_end, 1);
                }
            }

            let net = b.build();
            let graph = explore(&net, &ExploreConfig::default(), &[]);
            let ctx = EvalContext::new(&net, &db, &graph);
            find_atomicity_violations(&ctx)
                .into_iter()
                .any(|w| w.pattern == AtomicityPattern::WeakMemoryMessagePassing)
        };

        assert!(!run_case(SyncMode::SharedMutex), "Mutex-synchronized Relaxed MP must NOT report WeakMP");
        assert!(run_case(SyncMode::DisjointMutexes), "Disjoint-mutex Relaxed MP MUST still report WeakMP");
        assert!(!run_case(SyncMode::Channel), "Channel-synchronized Relaxed MP must NOT report WeakMP");
        assert!(!run_case(SyncMode::ThreadJoin), "Join-synchronized Relaxed MP must NOT report WeakMP");
    }

    #[test]
    fn av2_extracts_matching_store_as_op1_ignoring_earlier_load() {
        let mut db = DiagnosticDb::new();
        let s0 = db.intern("victim");
        let s1 = db.intern("intruder");
        let u0 = db.add_exec_unit(crate::ir::ExecUnitKind::MainThread, "victim".into(), s0, SourceAnchorId::NONE);
        let u1 = db.add_exec_unit(crate::ir::ExecUnitKind::OsThread, "intruder".into(), s1, SourceAnchorId::NONE);
        let res = db.add_resource("X".into(), None, ResourceKind::AtomicCell { default_ord: AtomicOrd::SeqCst }, SourceAnchorId::NONE, 0, 0);

        let mut b = NetBuilder::new();
        let p0_0 = b.add_place("p0_0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p0_1 = b.add_place("p0_1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p0_2 = b.add_place("p0_2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p0_end = b.add_place("p0_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let p1_0 = b.add_place("p1_0".into(), PlaceRoleKind::Control(u1), 1, Some(1), SourceAnchorId::NONE);
        let p1_end = b.add_place("p1_end".into(), PlaceRoleKind::FuncEnd(u1), 0, Some(1), SourceAnchorId::NONE);

        // Victim does Load -> Store -> Load while intruder stores concurrently.
        let t_prior_load = b.add_transition("v_prior_load".into(), Some(u0), SemanticAction::AtomicLoad { unit: u0, res, ord: AtomicOrd::SeqCst }, SourceAnchorId::NONE);
        b.add_input(p0_0, t_prior_load, 1);
        b.add_output(t_prior_load, p0_1, 1);

        let t_store = b.add_transition("v_store".into(), Some(u0), SemanticAction::AtomicStore { unit: u0, res, ord: AtomicOrd::SeqCst }, SourceAnchorId::NONE);
        b.add_input(p0_1, t_store, 1);
        b.add_output(t_store, p0_2, 1);

        let t_final_load = b.add_transition("v_final_load".into(), Some(u0), SemanticAction::AtomicLoad { unit: u0, res, ord: AtomicOrd::SeqCst }, SourceAnchorId::NONE);
        b.add_input(p0_2, t_final_load, 1);
        b.add_output(t_final_load, p0_end, 1);

        let t_intruder = b.add_transition("i_store".into(), Some(u1), SemanticAction::AtomicStore { unit: u1, res, ord: AtomicOrd::SeqCst }, SourceAnchorId::NONE);
        b.add_input(p1_0, t_intruder, 1);
        b.add_output(t_intruder, p1_end, 1);

        let net = b.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let ctx = EvalContext::new(&net, &db, &graph);
        let av2 = find_atomicity_violations(&ctx)
            .into_iter()
            .find(|w| w.pattern == AtomicityPattern::Av2StoreStoreLoad)
            .expect("expected AV2 witness");
        assert_eq!(
            av2.op1_trans, t_store,
            "AV2 op1 must be the victim Store, not the earlier Load"
        );
        assert_eq!(av2.op2_trans, t_intruder);
        assert_eq!(av2.op3_trans, t_final_load);
    }

    #[test]
    fn atomic_rmw_acts_as_both_read_and_write_and_stage1_resets_on_victim_completion() {
        let mut db = DiagnosticDb::new();
        let s0 = db.intern("victim");
        let s1 = db.intern("intruder");
        let u0 = db.add_exec_unit(crate::ir::ExecUnitKind::MainThread, "victim".into(), s0, SourceAnchorId::NONE);
        let u1 = db.add_exec_unit(crate::ir::ExecUnitKind::OsThread, "intruder".into(), s1, SourceAnchorId::NONE);
        let res = db.add_resource("X".into(), None, ResourceKind::AtomicCell { default_ord: AtomicOrd::SeqCst }, SourceAnchorId::NONE, 0, 0);

        // 1. Victim Store -> Intruder Rmw -> Victim Rmw must detect AV2 (Rmw acts as Read for op3 & Write for op2)!
        let mut b1 = NetBuilder::new();
        let p0 = b1.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p1 = b1.add_place("p1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p2 = b1.add_place("p2".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let q0 = b1.add_place("q0".into(), PlaceRoleKind::Control(u1), 1, Some(1), SourceAnchorId::NONE);
        let q1 = b1.add_place("q1".into(), PlaceRoleKind::FuncEnd(u1), 0, Some(1), SourceAnchorId::NONE);

        let t_v_store = b1.add_transition("v_store".into(), Some(u0), SemanticAction::AtomicStore { unit: u0, res, ord: AtomicOrd::SeqCst }, SourceAnchorId::NONE);
        b1.add_input(p0, t_v_store, 1);
        b1.add_output(t_v_store, p1, 1);

        let t_v_rmw = b1.add_transition("v_rmw".into(), Some(u0), SemanticAction::AtomicRmw { unit: u0, res, ord: AtomicOrd::SeqCst }, SourceAnchorId::NONE);
        b1.add_input(p1, t_v_rmw, 1);
        b1.add_output(t_v_rmw, p2, 1);

        let t_i_rmw = b1.add_transition("i_rmw".into(), Some(u1), SemanticAction::AtomicRmw { unit: u1, res, ord: AtomicOrd::SeqCst }, SourceAnchorId::NONE);
        b1.add_input(q0, t_i_rmw, 1);
        b1.add_output(t_i_rmw, q1, 1);

        let net1 = b1.build();
        let g1 = explore(&net1, &ExploreConfig::default(), &[]);
        let ctx1 = EvalContext::new(&net1, &db, &g1);
        let found1 = find_atomicity_violations(&ctx1);
        assert!(
            found1.iter().any(|w| {
                w.pattern == AtomicityPattern::Av2StoreStoreLoad
                    && w.op1_trans == t_v_store
                    && w.op2_trans == t_i_rmw
                    && w.op3_trans == t_v_rmw
            }),
            "AtomicRmw must serve as Read (op3) and Write (op2) in AV2: {found1:?}"
        );

        // 2. Victim completes Load -> Store BEFORE intruder is released, then intruder stores,
        //    then victim does a standalone Store (no second Load): stage 1 reset must prevent false AV1!
        let mut b2 = NetBuilder::new();
        let v0 = b2.add_place("v0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let v1 = b2.add_place("v1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let v2 = b2.add_place("v2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let v_end = b2.add_place("v_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let i0 = b2.add_place("i0".into(), PlaceRoleKind::Control(u1), 0, Some(1), SourceAnchorId::NONE);
        let i_done = b2.add_place("i_done".into(), PlaceRoleKind::Control(u1), 0, Some(1), SourceAnchorId::NONE);
        let i_end = b2.add_place("i_end".into(), PlaceRoleKind::FuncEnd(u1), 0, Some(1), SourceAnchorId::NONE);

        let t_load = b2.add_transition("v_load".into(), Some(u0), SemanticAction::AtomicLoad { unit: u0, res, ord: AtomicOrd::SeqCst }, SourceAnchorId::NONE);
        b2.add_input(v0, t_load, 1);
        b2.add_output(t_load, v1, 1);

        // Victim finishes its Store1 and only THEN enables intruder!
        let t_store1 = b2.add_transition("v_store1".into(), Some(u0), SemanticAction::AtomicStore { unit: u0, res, ord: AtomicOrd::SeqCst }, SourceAnchorId::NONE);
        b2.add_input(v1, t_store1, 1);
        b2.add_output(t_store1, v2, 1);
        b2.add_output(t_store1, i0, 1);

        let t_int = b2.add_transition("i_store".into(), Some(u1), SemanticAction::AtomicStore { unit: u1, res, ord: AtomicOrd::SeqCst }, SourceAnchorId::NONE);
        b2.add_input(i0, t_int, 1);
        b2.add_output(t_int, i_done, 1);
        b2.add_output(t_int, i_end, 1);

        let t_store2 = b2.add_transition("v_store2".into(), Some(u0), SemanticAction::AtomicStore { unit: u0, res, ord: AtomicOrd::SeqCst }, SourceAnchorId::NONE);
        b2.add_input(v2, t_store2, 1);
        b2.add_input(i_done, t_store2, 1);
        b2.add_output(t_store2, v_end, 1);

        let net2 = b2.build();
        let g2 = explore(&net2, &ExploreConfig::default(), &[]);
        let ctx2 = EvalContext::new(&net2, &db, &g2);
        let found2 = find_atomicity_violations(&ctx2);
        assert!(
            !found2
                .iter()
                .any(|w| w.pattern == AtomicityPattern::Av1LoadStoreStore),
            "stage 1 must reset when victim completes Store before intruder runs; false AV1: {found2:?}"
        );
    }
}
