//! Stage 2 translation: Concurrency IR (`CirProgram`) -> bounded extended P/T net (`CompiledNet`).
//!
//! # Static Topology Invariant
//! Each non-summarized `CirFunc` compiles to **exactly one** static subnet (`FuncStart(u)` ->
//! basic-block `Control(u)` places -> `FuncEnd(u)`, all `capacity == Some(1)`). Static cloning or
//! unfolding of MIR functions into multiple copies is prohibited; only balanced acyclic helper
//! leaves may be compressed via `FuncSummary` (`Pure`/`OpaqueWrapper`/`InlineLeaf`/`InlineGraph`).
//!
//! # Resource Unification & Canonical Subnet Rules
//! - **PTA `AllocId` resources** (locks, semaphores, condvars, Tokio `Notify`, barriers, `OnceCell`,
//!   atomics, shared memory): unified non-transitively by `resolve_alloc_resources`
//!   (`alias_unifier.rs`); multi-target keys branch non-deterministically and track ownership with
//!   `HeldGuard` places.
//! - **Channels**: unified by type-paired `(ChannelKind, elem_ty)` independently of PTA `AllocId`.
//! - **Control & calls**: `Call` forks `(wait_p, FuncStart(callee))` and joins `(wait_p, FuncEnd(callee))`;
//!   `PredicateFlag` uses `k` complementary 1-safe places guarded by `Read(1)`.
//! - **Primitives** (7 `PrimitiveModel` plugins in fixed priority order):
//!   - `Mutex`: `ResourcePool(1, 1)` (summary: `2, 2`), 2-step `AcquireTry -> ContendWait -> AcquireEnter`.
//!   - `RwLock` (write-preferring): `ResourcePool(C, C)` + `WriterWaiting(0, 16)`; writers consume `C`
//!     and queue on `WriterWaiting`; readers carry `Inhibitor(1)` on `WriterWaiting`.
//!   - `Semaphore(N)`: `ResourcePool(N, max(N, 16))` with weighted acquire/release.
//!   - `Condvar` / `TokioNotify`: `waiters`/`signal`/`woke_all` pools with `BroadcastTo` transfer arcs.
//!   - `Barrier(N)`: dual `BarrierPhase` places (`arrived`/`released`) with `Inhibitor` phase guards.
//!   - `Once` / `OnceLock`: `idle(1,1)` / `done(0,1)` with `Read(1)` fast path.
//!   - Channels: `items_ready`, optional `slots_free`/`rendezvous_ack`, `closed_flag`, `live_senders`,
//!     and dual-`Inhibitor(1)` EOF transition.
//!   - `tokio::select!` / `timeout`: `SelectWinCancel` carries the full transitive cancelled
//!     unit set, attaches `Reset` on losing branch places (including `--timer-order`
//!     `_contend_yield_wait` places because Pass 4a runs before Pass 4b), and chains
//!     deterministic `HeldGuard` release / per-candidate `ParkedWaiter` unpark transitions
//!     (`Inhibitor` skip).
//! - Any primitive terminator unhandled by plugins emits `ApproximationWarning::UnresolvedPrimitiveFallback`
//!   rather than silently degrading to `NoopControl`.

use std::collections::VecDeque;

use pn_ir::{
    AliasKey, AtomicOrd, CirFunc, CirProgram, CirSelectBranch, CirStmtOp, CirTerminator,
    CompiledNet, DiagnosticDb, ExecUnitId, ExecUnitKind, LockKind, NetArcKind, NetBuilder, PlaceId,
    PlaceRoleKind, ResourceId, SemanticAction, SharedAccessEvent, SourceAnchorId, TransId,
};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::alias_unifier::InvertedAliasLookup;
use crate::summary::{FuncSummary, FuncSummaryTable, InlineNode, InlineTerm, SummaryStep};
use crate::{atomics, channels, condvar_sync, shared_mem, sync_locks, tasks, tokio_async};

pub const DEFAULT_RWLOCK_CAPACITY: u16 = 10;
pub const DEFAULT_CHANNEL_CAPACITY: u16 = 16;

#[derive(Debug, Clone)]
pub struct LowerOptions {
    pub rwlock_capacity: u16,
    pub default_channel_capacity: u16,
    pub model_unwind_cleanup: bool,
    pub conservative_unknown_alias: bool,
    pub emit_shared_mem: bool,
    pub timer_ordering: bool,
    pub enable_modular_summaries: bool,
    pub active_lazy_predicates: FxHashSet<(u32, u32)>,
}

impl Default for LowerOptions {
    fn default() -> Self {
        Self {
            rwlock_capacity: DEFAULT_RWLOCK_CAPACITY,
            default_channel_capacity: DEFAULT_CHANNEL_CAPACITY,
            model_unwind_cleanup: false,
            conservative_unknown_alias: true,
            emit_shared_mem: true,
            timer_ordering: false,
            enable_modular_summaries: true,
            active_lazy_predicates: FxHashSet::default(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChannelPlaces {
    pub resource: ResourceId,
    pub items_ready: PlaceId,
    pub slots_free: Option<PlaceId>,
    pub rendezvous_ack: Option<PlaceId>,
    pub closed_flag: PlaceId,
    pub live_senders: PlaceId,
}

#[derive(Debug, Clone)]
pub struct HeldGuardMeta {
    pub func_id: u32,
    pub guard_key: AliasKey,
    pub place: PlaceId,
    pub unit: ExecUnitId,
    pub res: ResourceId,
    pub pool: PlaceId,
    pub weight: u16,
    pub is_write: bool,
}

#[derive(Debug, Clone)]
pub struct ParkedWaiterMeta {
    pub func_id: u32,
    pub bb: u32,
    pub place: PlaceId,
    pub unit: ExecUnitId,
    pub res: ResourceId,
    pub waiters_pool: PlaceId,
    pub alt_waiters_pool: Option<PlaceId>,
}

#[derive(Debug, Clone)]
pub struct PendingSelectCancel {
    pub parent_unit: ExecUnitId,
    pub win_t: TransId,
    pub win_unit: Option<ExecUnitId>,
    pub cancelled_funcs: Vec<u32>,
    pub cancelled_extra_units: Vec<ExecUnitId>,
    pub cancelled_extra_parked: Vec<ParkedWaiterMeta>,
    pub cancelled_synthetic_places: Vec<PlaceId>,
    pub target_bb_start: Option<PlaceId>,
    pub anchor: SourceAnchorId,
    pub label: String,
}

#[derive(Debug, Clone)]
pub struct TimerEpochSite {
    pub unit: ExecUnitId,
    pub epoch_ns: u64,
    pub place: PlaceId,
}

#[derive(Debug, Clone)]
pub struct PendingTimerWait {
    pub unit: ExecUnitId,
    pub epoch_ns: u64,
    pub wait_t: TransId,
    pub wait_arm_t: Option<TransId>,
    pub wake_t: TransId,
    pub site_place: PlaceId,
}

#[derive(Debug, Clone)]
pub struct PendingContendYield {
    pub unit: ExecUnitId,
    pub res: ResourceId,
    pub wait_p: PlaceId,
    pub pool_place: PlaceId,
    pub weight: u16,
    pub enter_action: SemanticAction,
    pub held_guard: Option<PlaceId>,
    pub target_bb_start: Option<PlaceId>,
    pub anchor: SourceAnchorId,
    pub label: String,
    pub writer_waiting_in: Option<PlaceId>,
    pub writer_waiting_inhibitor: Option<PlaceId>,
    pub parked_waiter_in: Option<PlaceId>,
}

#[derive(Default)]
pub struct ResourceTable {
    pub lock_guard_to_resource: FxHashMap<AliasKey, (ResourceId, PlaceId, LockKind)>,
    pub lock_receiver_lookup: InvertedAliasLookup<(ResourceId, PlaceId, LockKind)>,
    pub rwlock_writer_waiting: FxHashMap<ResourceId, PlaceId>,
    pub condvar_to_resource: FxHashMap<AliasKey, (ResourceId, PlaceId, PlaceId, PlaceId)>,
    pub condvar_lookup: InvertedAliasLookup<(ResourceId, PlaceId, PlaceId, PlaceId)>,
    pub notify_to_resource: FxHashMap<AliasKey, (ResourceId, PlaceId, PlaceId, PlaceId)>,
    pub notify_lookup: InvertedAliasLookup<(ResourceId, PlaceId, PlaceId, PlaceId)>,
    pub semaphore_to_resource: FxHashMap<AliasKey, (ResourceId, PlaceId)>,
    pub semaphore_lookup: InvertedAliasLookup<(ResourceId, PlaceId)>,
    pub semaphore_permit_to_resource: FxHashMap<AliasKey, (ResourceId, PlaceId, u16)>,
    pub channel_by_pair: FxHashMap<pn_ir::Spur, ChannelPlaces>,
    pub channel_lookup: InvertedAliasLookup<ChannelPlaces>,
    pub barrier_to_resource: FxHashMap<AliasKey, (ResourceId, PlaceId, PlaceId, u16)>,
    pub barrier_lookup: InvertedAliasLookup<(ResourceId, PlaceId, PlaceId, u16)>,
    pub once_to_resource: FxHashMap<AliasKey, (ResourceId, PlaceId, PlaceId)>,
    pub once_lookup: InvertedAliasLookup<(ResourceId, PlaceId, PlaceId)>,
    pub atomic_lookup: InvertedAliasLookup<(ResourceId, PlaceId, AtomicOrd)>,
    pub shared_mem_lookup: InvertedAliasLookup<ResourceId>,
    pub func_places: FxHashMap<u32, (PlaceId, PlaceId, ExecUnitId)>,
    pub func_callees: FxHashMap<u32, Vec<u32>>,
    pub func_summaries: FxHashMap<u32, FuncSummary>,
    pub cancellable_funcs: FxHashSet<u32>,
    pub held_guard_places: FxHashMap<(u32, AliasKey), HeldGuardMeta>,
    pub multi_guard_held: FxHashMap<(u32, AliasKey), Vec<(ResourceId, PlaceId, PlaceId, LockKind)>>,
    pub multi_permit_held: FxHashMap<(u32, AliasKey), Vec<(ResourceId, PlaceId, PlaceId, u16)>>,
    pub parked_waiter_places: FxHashMap<(u32, u32, ResourceId), ParkedWaiterMeta>,
    pub timer_site_places: FxHashMap<(ExecUnitId, u32, Option<usize>), TimerEpochSite>,
    pub unit_leading_timer: FxHashMap<ExecUnitId, (u32, u64, PlaceId)>,
    pub can_unwind_funcs: FxHashSet<u32>,
    pub func_unwind_ends: FxHashMap<u32, PlaceId>,
    pub func_end_to_unwind_end: FxHashMap<PlaceId, PlaceId>,
    pub unwind_sink: Option<PlaceId>,
}

/// Extensible plugin trait for modeling a concurrency primitive or language construct.
pub trait PrimitiveModel: Send + Sync {
    fn name(&self) -> &'static str;

    fn register_resources(
        &self,
        prog: &CirProgram,
        db: &mut DiagnosticDb,
        net: &mut NetBuilder,
        res: &mut ResourceTable,
        opts: &LowerOptions,
    );

    fn lower_term(
        &self,
        ctx: &mut LoweringCtx<'_>,
        bb: u32,
        bb_last: PlaceId,
        term: &CirTerminator,
    ) -> bool;

    fn lower_stmt(&self, _ctx: &mut LoweringCtx<'_>, _bb: u32, _op: &CirStmtOp) -> bool {
        false
    }
}

pub struct ModelRegistry {
    models: Vec<Box<dyn PrimitiveModel>>,
}

impl Default for ModelRegistry {
    fn default() -> Self {
        Self::with_builtins()
    }
}

impl ModelRegistry {
    pub fn empty() -> Self {
        Self { models: Vec::new() }
    }

    pub fn register(&mut self, model: Box<dyn PrimitiveModel>) {
        self.models.push(model);
    }

    pub fn with_builtins() -> Self {
        let mut reg = Self::empty();
        reg.register(Box::new(sync_locks::SyncLockModel));
        reg.register(Box::new(tokio_async::TokioAsyncModel));
        reg.register(Box::new(condvar_sync::CondvarBarrierOnceModel));
        reg.register(Box::new(channels::ChannelModel));
        reg.register(Box::new(atomics::AtomicModel));
        reg.register(Box::new(shared_mem::SharedMemModel));
        reg.register(Box::new(tasks::TaskControlModel));
        reg
    }
}

pub struct LoweringCtx<'a> {
    pub prog: &'a CirProgram,
    pub func: &'a CirFunc,
    pub unit: ExecUnitId,
    pub db: &'a mut DiagnosticDb,
    pub net: &'a mut NetBuilder,
    pub res: &'a ResourceTable,
    pub opts: &'a LowerOptions,
    pub bb_start: FxHashMap<u32, PlaceId>,
    pub bb_last: FxHashMap<u32, PlaceId>,
    pub return_join_place: Option<PlaceId>,
    pub return_trans: Option<TransId>,
    pub ordered_spawn_ends: VecDeque<PlaceId>,
    pub spawn_handle_end: FxHashMap<AliasKey, (PlaceId, Option<ExecUnitId>)>,
    pub vec_spawn_ends: FxHashMap<u32, VecDeque<(PlaceId, Option<ExecUnitId>)>>,
    /// Raw callee `FuncEnd` places already wired into this function's scoped-thread return join.
    pub scoped_return_ends: FxHashSet<PlaceId>,
    pub pending_shared_ops: Vec<SharedAccessEvent>,
    pub excluded_bbs: FxHashSet<u32>,
    pub pending_select_cancels: &'a mut Vec<PendingSelectCancel>,
    pub pending_timer_waits: &'a mut Vec<PendingTimerWait>,
    pub pending_contend_yields: &'a mut Vec<PendingContendYield>,
    pub pending_timer_urgency_resets: &'a mut Vec<(ExecUnitId, TransId)>,
    pub predicate_places: FxHashMap<(u32, u8), PlaceId>,
    pub predicate_variants: FxHashMap<u32, u8>,
}

impl<'a> LoweringCtx<'a> {
    pub fn bb_start_of(&self, bb: u32) -> Option<PlaceId> {
        self.bb_start.get(&bb).copied()
    }

    pub fn connect_to_target(&mut self, t: TransId, target: Option<u32>) {
        if let Some(target_bb) = target {
            if let Some(p) = self.bb_start_of(target_bb) {
                self.net.add_output(t, p, 1);
            } else if self.excluded_bbs.contains(&target_bb)
                && let Some(sink) = self
                    .res
                    .func_unwind_ends
                    .get(&self.func.id)
                    .copied()
                    .or(self.res.unwind_sink)
            {
                self.net.add_output(t, sink, 1);
            }
        }
    }

    pub fn add_control_place(&mut self, name: String, anchor: SourceAnchorId) -> PlaceId {
        self.net
            .add_place(name, PlaceRoleKind::Control(self.unit), 0, Some(1), anchor)
    }

    pub fn add_wait_ret_subnet(
        &mut self,
        base_name: &str,
        bb_last: PlaceId,
        enter_action: SemanticAction,
        ret_action: SemanticAction,
        anchor: SourceAnchorId,
        is_park_wait: Option<ResourceId>,
        is_contend_wait: Option<ResourceId>,
    ) -> (TransId, PlaceId, TransId) {
        let enter_t = self.net.add_transition(
            format!("{base_name}_enter"),
            Some(self.unit),
            enter_action,
            anchor,
        );
        self.net.add_input(bb_last, enter_t, 1);

        let wait_role = if let Some(res) = is_park_wait {
            PlaceRoleKind::ParkWait {
                unit: self.unit,
                res,
            }
        } else if let Some(res) = is_contend_wait {
            PlaceRoleKind::ContendWait {
                unit: self.unit,
                res,
            }
        } else {
            PlaceRoleKind::Control(self.unit)
        };
        let wait_p = self.net.add_place(
            format!("{base_name}_wait"),
            wait_role,
            0,
            Some(1),
            anchor,
        );
        self.net.add_output(enter_t, wait_p, 1);

        let ret_t = self.net.add_transition(
            format!("{base_name}_ret"),
            Some(self.unit),
            ret_action,
            anchor,
        );
        self.net.add_input(wait_p, ret_t, 1);

        (enter_t, wait_p, ret_t)
    }

    pub fn func_label(&self) -> &str {
        self.db.resolve(self.func.def_path)
    }

    pub fn ensure_return_exit(&mut self, anchor: SourceAnchorId) -> (PlaceId, TransId) {
        if let (Some(join_p), Some(ret_t)) = (self.return_join_place, self.return_trans) {
            return (join_p, ret_t);
        }
        let fn_name = self.func_label().to_string();
        let func_end = self.res.func_places[&self.func.id].1;
        let join_p = self.add_control_place(format!("{fn_name}_ret_join"), anchor);
        let ret_t = self.net.add_transition(
            format!("{fn_name}_return"),
            Some(self.unit),
            SemanticAction::FuncReturn { unit: self.unit },
            anchor,
        );
        self.net.add_input(join_p, ret_t, 1);
        self.net.add_output(ret_t, func_end, 1);
        self.return_join_place = Some(join_p);
        self.return_trans = Some(ret_t);
        (join_p, ret_t)
    }

    /// Returns a 1-safe place marked when either normal `c_end` or its paired panic
    /// `unwind_end` is reached. If the callee cannot unwind, returns `c_end` directly.
    pub fn merge_normal_and_unwind_end(
        &mut self,
        label: &str,
        c_end: PlaceId,
        anchor: SourceAnchorId,
    ) -> PlaceId {
        self.merge_normal_and_unwind_end_impl(label, c_end, None, anchor)
    }

    /// Guarded variant of [`Self::merge_normal_and_unwind_end`] that attaches `Read(guard_wait, 1)`
    /// to the `_norm` and `_unw` bridge transitions so an inactive call/join/select site can never
    /// steal a shared callee's completion token while another call site is waiting on it.
    pub fn merge_normal_and_unwind_end_guarded(
        &mut self,
        label: &str,
        c_end: PlaceId,
        guard_wait: PlaceId,
        anchor: SourceAnchorId,
    ) -> PlaceId {
        self.merge_normal_and_unwind_end_impl(label, c_end, Some(guard_wait), anchor)
    }

    fn merge_normal_and_unwind_end_impl(
        &mut self,
        label: &str,
        c_end: PlaceId,
        guard_wait: Option<PlaceId>,
        anchor: SourceAnchorId,
    ) -> PlaceId {
        let Some(&u_end) = self.res.func_end_to_unwind_end.get(&c_end) else {
            return c_end;
        };
        let done_p = self.add_control_place(format!("{label}_done"), anchor);
        let t_ok = self.net.add_transition(
            format!("{label}_norm"),
            Some(self.unit),
            SemanticAction::NoopControl,
            anchor,
        );
        if let Some(gw) = guard_wait {
            self.net.add_arc(gw, t_ok, NetArcKind::Read(1));
        }
        self.net.add_input(c_end, t_ok, 1);
        self.net.add_output(t_ok, done_p, 1);
        let t_unw = self.net.add_transition(
            format!("{label}_unw"),
            Some(self.unit),
            SemanticAction::NoopControl,
            anchor,
        );
        if let Some(gw) = guard_wait {
            self.net.add_arc(gw, t_unw, NetArcKind::Read(1));
        }
        self.net.add_input(u_end, t_unw, 1);
        self.net.add_output(t_unw, done_p, 1);
        done_p
    }
}

pub fn compile_cir_to_net(
    prog: &CirProgram,
    db: &mut DiagnosticDb,
    registry: &ModelRegistry,
    opts: &LowerOptions,
) -> CompiledNet {
    let mut net = NetBuilder::new();
    let mut res = ResourceTable::default();

    let unwind_sink = net.add_place(
        "unwind_sink".to_string(),
        PlaceRoleKind::UnwindSink,
        0,
        None,
        SourceAnchorId::NONE,
    );
    net.unwind_sink = Some(unwind_sink);
    res.unwind_sink = Some(unwind_sink);

    if opts.enable_modular_summaries {
        res.func_summaries =
            FuncSummaryTable::compute_with_unwind(prog, db, opts.model_unwind_cleanup);
    }

    // 1. Register ExecUnit + Function Start/End places.
    let mut scoped_callees: FxHashSet<u32> = FxHashSet::default();
    let mut rayon_callees: FxHashSet<u32> = FxHashSet::default();
    let mut async_spawned_callees: FxHashSet<u32> = FxHashSet::default();
    for f in &prog.funcs {
        for blk in &f.blocks {
            match &blk.term {
                CirTerminator::Spawn {
                    kind: pn_ir::SpawnKind::ScopedThread,
                    callee_func: Some(cid),
                    ..
                } => {
                    scoped_callees.insert(*cid);
                }
                CirTerminator::Spawn {
                    kind: pn_ir::SpawnKind::TokioTask,
                    callee_func: Some(cid),
                    ..
                } => {
                    async_spawned_callees.insert(*cid);
                }
                CirTerminator::RayonJoin { callees, .. } => {
                    rayon_callees.extend(callees.iter().copied());
                }
                _ => {}
            }
        }
    }

    for func in &prog.funcs {
        if res.func_summaries.contains_key(&func.id) {
            continue;
        }
        let fn_name = db.resolve(func.def_path).to_string();
        let unit_kind = if func.is_entry {
            ExecUnitKind::MainThread
        } else if func.is_coroutine || async_spawned_callees.contains(&func.id) {
            ExecUnitKind::AsyncTask
        } else if scoped_callees.contains(&func.id) {
            ExecUnitKind::ScopedThread
        } else if rayon_callees.contains(&func.id) {
            ExecUnitKind::RayonTask
        } else {
            ExecUnitKind::OsThread
        };
        let unit = db.add_exec_unit(
            unit_kind,
            fn_name.clone(),
            func.def_path,
            func.blocks.first().map_or(SourceAnchorId::NONE, |b| b.anchor),
        );
        let init = u16::from(func.is_entry);
        let start = net.add_place(
            format!("{fn_name}_start"),
            PlaceRoleKind::FuncStart(unit),
            init,
            Some(1),
            SourceAnchorId::NONE,
        );
        let end = net.add_place(
            format!("{fn_name}_end"),
            PlaceRoleKind::FuncEnd(unit),
            0,
            Some(1),
            SourceAnchorId::NONE,
        );
        if func.is_entry {
            net.entry_start = Some(start);
            net.entry_end = Some(end);
        }
        res.func_places.insert(func.id, (start, end, unit));
    }

    // 1.5 Compute functions that can unwind (seeded from explicit `Panic`
    // terminators and transitively closed upward through `Call`, `DropGlueCall`,
    // `OnceCall`, `AsyncCombinator`, `AsyncTimeout`, and `RayonJoin`) and allocate
    // dedicated clean unwind exit places so callers/`join()`/`select!`/`timeout`
    // do not hang forever in `unwind_sink`.
    let mut can_unwind: FxHashSet<u32> = FxHashSet::default();
    for func in &prog.funcs {
        if func
            .blocks
            .iter()
            .any(|b| matches!(b.term, CirTerminator::Panic { .. }))
        {
            can_unwind.insert(func.id);
        }
    }
    loop {
        let mut changed = false;
        for func in &prog.funcs {
            if can_unwind.contains(&func.id) {
                continue;
            }
            let calls_unwind = func.blocks.iter().any(|b| match &b.term {
                CirTerminator::Call { callee_funcs, .. }
                | CirTerminator::DropGlueCall { callee_funcs, .. } => {
                    callee_funcs.iter().any(|cid| can_unwind.contains(cid))
                }
                CirTerminator::OnceCall {
                    init_func: Some(cid), ..
                }
                | CirTerminator::AsyncTimeout {
                    inner_func: Some(cid), ..
                } => can_unwind.contains(cid),
                CirTerminator::AsyncCombinator {
                    branch_funcs,
                    branches,
                    ..
                } => {
                    branch_funcs.iter().any(|cid| can_unwind.contains(cid))
                        || branches.iter().any(|br| {
                            matches!(br, CirSelectBranch::Coroutine(cid) if can_unwind.contains(cid))
                        })
                }
                CirTerminator::RayonJoin { callees, .. } => {
                    callees.iter().any(|cid| can_unwind.contains(cid))
                }
                _ => false,
            });
            if calls_unwind {
                can_unwind.insert(func.id);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for func in &prog.funcs {
        if can_unwind.contains(&func.id)
            && let Some(&(_, end_p, unit)) = res.func_places.get(&func.id)
        {
            let fn_name = db.resolve(func.def_path).to_string();
            let unwind_end = net.add_place(
                format!("{fn_name}_unwind_end"),
                PlaceRoleKind::FuncEnd(unit),
                0,
                Some(1),
                SourceAnchorId::NONE,
            );
            res.func_unwind_ends.insert(func.id, unwind_end);
            res.func_end_to_unwind_end.insert(end_p, unwind_end);
        }
    }
    res.can_unwind_funcs = can_unwind;

    // 2. Let every PrimitiveModel collect & unify resources.
    for model in &registry.models {
        model.register_resources(prog, db, &mut net, &mut res, opts);
    }

    // 2.5 Build intra-procedural callee map + cancellable select! branch closure and
    // pre-allocate HeldGuard / ParkedWaiter tracker places for deterministic CoroutineDrop cleanup.
    prepare_select_cancellable_resources(prog, &mut net, &mut res, opts);
    prepare_timer_epoch_places(prog, &mut net, &mut res, opts);
    let mut pending_select_cancels: Vec<PendingSelectCancel> = Vec::new();
    let mut pending_timer_waits: Vec<PendingTimerWait> = Vec::new();
    let mut pending_contend_yields: Vec<PendingContendYield> = Vec::new();
    let mut pending_timer_urgency_resets: Vec<(ExecUnitId, TransId)> = Vec::new();

    // Pre-allocate multi-target tracking places before lowering so LockAcquire / LockRelease /
    // Drop / SemaphoreAcquire / SemaphoreRelease can run in any basic-block order.
    prepare_multi_target_held_places(prog, &mut net, &mut res, opts);

    // 3. Lower each function's basic blocks.
    for func in &prog.funcs {
        let Some(&(func_start, func_end, unit)) = res.func_places.get(&func.id) else {
            continue;
        };
        let fn_name = db.resolve(func.def_path).to_string();

        let mut ctx = LoweringCtx {
            prog,
            func,
            unit,
            db,
            net: &mut net,
            res: &res,
            opts,
            bb_start: FxHashMap::default(),
            bb_last: FxHashMap::default(),
            return_join_place: None,
            return_trans: None,
            ordered_spawn_ends: VecDeque::new(),
            spawn_handle_end: FxHashMap::default(),
            vec_spawn_ends: FxHashMap::default(),
            scoped_return_ends: FxHashSet::default(),
            pending_shared_ops: Vec::new(),
            excluded_bbs: FxHashSet::default(),
            pending_select_cancels: &mut pending_select_cancels,
            pending_timer_waits: &mut pending_timer_waits,
            pending_contend_yields: &mut pending_contend_yields,
            pending_timer_urgency_resets: &mut pending_timer_urgency_resets,
            predicate_places: FxHashMap::default(),
            predicate_variants: FxHashMap::default(),
        };

        for decl in &func.predicates {
            if decl.lazy && !opts.active_lazy_predicates.contains(&(func.id, decl.id)) {
                continue;
            }
            let k = decl.num_variants.max(1);
            ctx.predicate_variants.insert(decl.id, k);
            let init_v = decl.initial_variant.filter(|&v| v < k).unwrap_or(0);
            for v in 0..k {
                let p = ctx.net.add_place(
                    format!("{fn_name}_pred{}_v{}", decl.id, v),
                    PlaceRoleKind::PredicateFlag {
                        id: decl.id,
                        variant: v,
                    },
                    u16::from(v == init_v),
                    Some(1),
                    SourceAnchorId::NONE,
                );
                ctx.predicate_places.insert((decl.id, v), p);
            }
        }

        let has_panic_unwind = func
            .blocks
            .iter()
            .any(|b| matches!(b.term, CirTerminator::Panic { unwind: Some(_), .. }));
        let calls_unwinding_callee = func.blocks.iter().any(|b| match &b.term {
            CirTerminator::Call {
                callee_funcs,
                unwind: Some(_),
                ..
            }
            | CirTerminator::DropGlueCall {
                callee_funcs,
                unwind: Some(_),
                ..
            } => callee_funcs
                .iter()
                .any(|cid| ctx.res.can_unwind_funcs.contains(cid)),
            _ => false,
        });
        let include_cleanup = opts.model_unwind_cleanup
            || has_panic_unwind
            || calls_unwinding_callee
            || func.blocks.iter().any(|b| {
                b.is_cleanup
                    && matches!(
                        b.term,
                        CirTerminator::DropGlueCall { .. }
                            | CirTerminator::LockAcquire { .. }
                            | CirTerminator::LockRelease { .. }
                    )
            });
        for block in &func.blocks {
            if block.is_cleanup && !include_cleanup {
                ctx.excluded_bbs.insert(block.id);
                continue;
            }
            let p = ctx.net.add_place(
                format!("{fn_name}_bb{}", block.id),
                PlaceRoleKind::Control(unit),
                0,
                Some(1),
                block.anchor,
            );
            ctx.bb_start.insert(block.id, p);
            ctx.bb_last.insert(block.id, p);
        }

        if !opts.model_unwind_cleanup
            && (!ctx.excluded_bbs.is_empty()
                || func.blocks.iter().any(|b| {
                    matches!(
                        b.term,
                        CirTerminator::LockAcquire { unwind: Some(_), .. }
                            | CirTerminator::Call { unwind: Some(_), .. }
                            | CirTerminator::DropGlueCall { unwind: Some(_), .. }
                    )
                }))
        {
            ctx.db
                .push_warning(pn_ir::ApproximationWarning::CleanupPathSimplified {
                    func_name: fn_name.clone(),
                });
        }

        // Entry start -> (optional unknown-predicate havoc chain) -> bb0
        if let Some(bb0) = ctx.bb_start_of(0) {
            let start_t = ctx.net.add_transition(
                format!("{fn_name}_start_t"),
                Some(unit),
                SemanticAction::FuncStart { unit },
                func.blocks.first().map_or(SourceAnchorId::NONE, |b| b.anchor),
            );
            ctx.net.add_input(func_start, start_t, 1);

            let unknown_preds: Vec<_> = func
                .predicates
                .iter()
                .filter(|d| {
                    d.initial_variant.is_none()
                        && d.num_variants > 1
                        && (!d.lazy || opts.active_lazy_predicates.contains(&(func.id, d.id)))
                })
                .collect();
            if unknown_preds.is_empty() {
                ctx.net.add_output(start_t, bb0, 1);
            } else {
                let mut cur_pc = ctx.add_control_place(
                    format!("{fn_name}_pred_init0"),
                    SourceAnchorId::NONE,
                );
                ctx.net.add_output(start_t, cur_pc, 1);
                for (step, decl) in unknown_preds.iter().enumerate() {
                    let next_pc = if step + 1 == unknown_preds.len() {
                        bb0
                    } else {
                        ctx.add_control_place(
                            format!("{fn_name}_pred_init{}", step + 1),
                            SourceAnchorId::NONE,
                        )
                    };
                    for from_v in 0..decl.num_variants {
                        let p_from = ctx.predicate_places[&(decl.id, from_v)];
                        for to_v in 0..decl.num_variants {
                            let p_to = ctx.predicate_places[&(decl.id, to_v)];
                            let ht = ctx.net.add_transition(
                                format!("{fn_name}_pred{}_init_{from_v}_to_{to_v}", decl.id),
                                Some(unit),
                                SemanticAction::NoopControl,
                                SourceAnchorId::NONE,
                            );
                            ctx.net.add_input(cur_pc, ht, 1);
                            ctx.net.add_input(p_from, ht, 1);
                            ctx.net.add_output(ht, next_pc, 1);
                            ctx.net.add_output(ht, p_to, 1);
                        }
                    }
                    cur_pc = next_pc;
                }
            }
        }

        // Pre-populate Spawn handle/Vec/ordered target maps across all non-excluded blocks
        // in CFG order before lowering terminators so `Join` resolves cleanly even when
        // its basic-block ID precedes the corresponding `Spawn` block ID.
        prepopulate_spawn_targets(&mut ctx);

        for block in &func.blocks {
            if ctx.excluded_bbs.contains(&block.id) {
                continue;
            }

            for (op_idx, op) in block.ops.iter().enumerate() {
                if lower_predicate_stmt(&mut ctx, &fn_name, block.id, op_idx, op) {
                    continue;
                }
                for model in &registry.models {
                    if model.lower_stmt(&mut ctx, block.id, op) {
                        break;
                    }
                }
            }

            // Flush merged shared memory operations for this basic block.
            shared_mem::flush_block_shared_ops(&mut ctx, block.id, block.anchor);

            let bb_last = ctx.bb_last[&block.id];
            let mut handled = false;
            for model in &registry.models {
                if model.lower_term(&mut ctx, block.id, bb_last, &block.term) {
                    handled = true;
                    break;
                }
            }
            if !handled {
                lower_default_terminator(&mut ctx, block.id, bb_last, func_end, &block.term);
            }
        }

        // For any coroutine reachable from a `tokio::select!` branch that both performs an
        // irreversible side-effect (channel send/recv, atomic store/rmw, shared write) AND
        // contains an await/park suspension point, mark those side-effect transitions with a
        // 1-safe `UncommittedEffect` place cleared on normal `FuncReturn` (`D-001` `PN042`).
        if res.cancellable_funcs.contains(&func.id) {
            attach_uncommitted_effects_for_unit(&mut net, db, unit, &fn_name);
        }
    }

    // 4a. Wire explicit timer-epoch urgency constraints (`--timer-order`) before
    // finalizing `select!` cancellations so any `_contend_yield_wait` (`ContendWait`)
    // places synthesized here are automatically reset by winning `select!` transitions.
    finalize_timer_ordering(
        &mut net,
        &res,
        opts,
        &pending_select_cancels,
        &pending_timer_waits,
        &pending_contend_yields,
        &pending_timer_urgency_resets,
    );

    // 4b. Lower mid-suspend `select!` cancellation chains now that all units,
    // timer-yield `ContendWait` places, `HeldGuard`, and `ParkedWaiter` places exist.
    finalize_select_cancellations(&mut net, &res, &pending_select_cancels);

    net.build()
}

/// Pre-populates `spawn_handle_end`, `vec_spawn_ends`, and `ordered_spawn_ends` across all
/// non-excluded blocks of `ctx.func` in CFG breadth-first order (followed by any remaining
/// blocks in declaration order) so `Join` resolves regardless of basic-block numbering.
fn prepopulate_spawn_targets(ctx: &mut LoweringCtx<'_>) {
    let block_by_id: FxHashMap<u32, usize> = ctx
        .func
        .blocks
        .iter()
        .enumerate()
        .map(|(idx, b)| (b.id, idx))
        .collect();

    let mut visit_order: Vec<usize> = Vec::with_capacity(ctx.func.blocks.len());
    let mut visited: FxHashSet<u32> = FxHashSet::default();
    let mut queue: VecDeque<u32> = VecDeque::new();
    if block_by_id.contains_key(&0) && !ctx.excluded_bbs.contains(&0) {
        visited.insert(0);
        queue.push_back(0);
    }
    while let Some(bb_id) = queue.pop_front() {
        let Some(&idx) = block_by_id.get(&bb_id) else {
            continue;
        };
        visit_order.push(idx);
        let blk = &ctx.func.blocks[idx];
        let mut push_succ = |succ: u32| {
            if !ctx.excluded_bbs.contains(&succ)
                && block_by_id.contains_key(&succ)
                && visited.insert(succ)
            {
                queue.push_back(succ);
            }
        };
        match &blk.term {
            CirTerminator::Goto { target } => push_succ(*target),
            CirTerminator::Switch { targets, .. } => {
                for &t in targets {
                    push_succ(t);
                }
            }
            CirTerminator::Return {
                suspend_resume_bb: Some(t),
                ..
            } => push_succ(*t),
            CirTerminator::Unwind {
                cleanup_target: Some(t),
                ..
            }
            | CirTerminator::Panic { unwind: Some(t), .. } => push_succ(*t),
            CirTerminator::LockAcquire { target, unwind, .. }
            | CirTerminator::Call { target, unwind, .. }
            | CirTerminator::DropGlueCall { target, unwind, .. } => {
                if let Some(t) = target {
                    push_succ(*t);
                }
                if let Some(u) = unwind {
                    push_succ(*u);
                }
            }
            CirTerminator::ChannelRecv {
                target, eof_target, ..
            } => {
                if let Some(t) = target {
                    push_succ(*t);
                }
                if let Some(e) = eof_target {
                    push_succ(*e);
                }
            }
            CirTerminator::LockRelease { target, .. }
            | CirTerminator::SemaphoreAcquire { target, .. }
            | CirTerminator::SemaphoreRelease { target, .. }
            | CirTerminator::CondvarWait { target, .. }
            | CirTerminator::CondvarNotify { target, .. }
            | CirTerminator::TokioNotifyWait { target, .. }
            | CirTerminator::TokioNotifySignal { target, .. }
            | CirTerminator::ChannelSend { target, .. }
            | CirTerminator::ChannelClose { target, .. }
            | CirTerminator::ChannelClone { target, .. }
            | CirTerminator::BarrierWait { target, .. }
            | CirTerminator::OnceCall { target, .. }
            | CirTerminator::AtomicAccess { target, .. }
            | CirTerminator::Spawn { target, .. }
            | CirTerminator::Join { target, .. }
            | CirTerminator::RayonJoin { target, .. }
            | CirTerminator::AsyncCombinator { target, .. }
            | CirTerminator::AsyncTimerWait { target, .. }
            | CirTerminator::AsyncTimeout { target, .. }
            | CirTerminator::CancelUnsafeOp { target, .. }
            | CirTerminator::BlockingSyscall { target, .. }
            | CirTerminator::Drop { target, .. }
            | CirTerminator::Fallthrough { target, .. } => {
                if let Some(t) = target {
                    push_succ(*t);
                }
            }
            CirTerminator::Return {
                suspend_resume_bb: None,
                ..
            }
            | CirTerminator::Unwind {
                cleanup_target: None,
                ..
            }
            | CirTerminator::Panic { unwind: None, .. }
            | CirTerminator::CoroutineDrop { .. }
            | CirTerminator::Terminal { .. } => {}
        }
    }
    for (idx, blk) in ctx.func.blocks.iter().enumerate() {
        if !ctx.excluded_bbs.contains(&blk.id) && visited.insert(blk.id) {
            visit_order.push(idx);
        }
    }

    for idx in visit_order {
        let blk = &ctx.func.blocks[idx];
        if let CirTerminator::Spawn {
            callee_func,
            handle_local,
            vec_root_local,
            ..
        } = &blk.term
            && let Some(fid) = callee_func
            && let Some(&(_, c_end, cu)) = ctx.res.func_places.get(fid)
        {
            ctx.ordered_spawn_ends.push_back(c_end);
            if let Some(hk) = handle_local {
                ctx.spawn_handle_end.insert(*hk, (c_end, Some(cu)));
            }
            if let Some(vec_l) = vec_root_local {
                ctx.vec_spawn_ends
                    .entry(*vec_l)
                    .or_default()
                    .push_back((c_end, Some(cu)));
            }
        }
    }
}

fn collect_transitive_callees(
    roots: &[u32],
    func_callees: &FxHashMap<u32, Vec<u32>>,
) -> FxHashSet<u32> {
    let mut visited = FxHashSet::default();
    let mut queue = VecDeque::new();
    for &r in roots {
        if visited.insert(r) {
            queue.push_back(r);
        }
    }
    while let Some(cur) = queue.pop_front() {
        if let Some(callees) = func_callees.get(&cur) {
            for &c in callees {
                if visited.insert(c) {
                    queue.push_back(c);
                }
            }
        }
    }
    visited
}

fn prepare_select_cancellable_resources(
    prog: &CirProgram,
    net: &mut NetBuilder,
    res: &mut ResourceTable,
    opts: &LowerOptions,
) {
    let mut select_roots = Vec::new();
    for func in &prog.funcs {
        let mut callees = Vec::new();
        for block in &func.blocks {
            match &block.term {
                CirTerminator::Call { callee_funcs, .. } => {
                    callees.extend(callee_funcs.iter().copied());
                }
                CirTerminator::DropGlueCall { callee_funcs, .. } => {
                    callees.extend(callee_funcs.iter().copied());
                }
                CirTerminator::AsyncTimeout {
                    inner_func: Some(fid),
                    ..
                } => {
                    select_roots.push(*fid);
                    callees.push(*fid);
                }
                CirTerminator::OnceCall {
                    init_func: Some(fid), ..
                } => {
                    callees.push(*fid);
                }
                CirTerminator::AsyncCombinator {
                    is_select,
                    branches,
                    branch_funcs,
                    ..
                } => {
                    let fids: Vec<u32> = if !branches.is_empty() {
                        branches
                            .iter()
                            .filter_map(|b| match b {
                                CirSelectBranch::Coroutine(fid) => Some(*fid),
                                _ => None,
                            })
                            .collect()
                    } else {
                        branch_funcs.clone()
                    };
                    if *is_select {
                        select_roots.extend(fids.iter().copied());
                    }
                    callees.extend(fids);
                }
                _ => {}
            }
        }
        callees.sort_unstable();
        callees.dedup();
        if !callees.is_empty() {
            res.func_callees.insert(func.id, callees);
        }
    }

    if select_roots.is_empty() {
        return;
    }

    res.cancellable_funcs = collect_transitive_callees(&select_roots, &res.func_callees);

    for func in &prog.funcs {
        if !res.cancellable_funcs.contains(&func.id) {
            continue;
        }
        let Some(&(_, _, unit)) = res.func_places.get(&func.id) else {
            continue;
        };
        for block in &func.blocks {
            match &block.term {
                CirTerminator::LockAcquire {
                    kind,
                    guard_key,
                    receiver_key,
                    anchor,
                    ..
                } => {
                    let is_single_guard = res.lock_guard_to_resource.contains_key(guard_key);
                    let lock_candidates: Vec<(ResourceId, PlaceId, LockKind)> =
                        if let Some(entry) = res.lock_guard_to_resource.get(guard_key).copied() {
                            vec![entry]
                        } else {
                            let mut seen_res = FxHashSet::default();
                            let mut out = Vec::new();
                            for m in res
                                .lock_receiver_lookup
                                .find_matches(receiver_key, &prog.pts)
                            {
                                if m.2.is_async() == kind.is_async()
                                    && m.2.is_rwlock() == kind.is_rwlock()
                                    && seen_res.insert(m.0)
                                {
                                    out.push(m);
                                    if out.len() >= 8 {
                                        break;
                                    }
                                }
                            }
                            out
                        };
                    for (res_id, pool_place, resolved_kind) in lock_candidates {
                        let eff = if resolved_kind.is_rwlock() {
                            *kind
                        } else {
                            resolved_kind
                        };
                        let is_write = eff.is_write_or_exclusive();
                        let weight = if eff.is_rwlock() && is_write {
                            opts.rwlock_capacity
                        } else {
                            1
                        };
                        if is_single_guard {
                            res.held_guard_places
                                .entry((func.id, *guard_key))
                                .or_insert_with(|| {
                                    let p = net.add_place(
                                        format!(
                                            "held_u{}_r{}_l{}_{}",
                                            unit.index(),
                                            res_id.index(),
                                            guard_key.local,
                                            guard_key.slot_tag()
                                        ),
                                        PlaceRoleKind::HeldGuard { unit, res: res_id },
                                        0,
                                        Some(1),
                                        *anchor,
                                    );
                                    HeldGuardMeta {
                                        func_id: func.id,
                                        guard_key: *guard_key,
                                        place: p,
                                        unit,
                                        res: res_id,
                                        pool: pool_place,
                                        weight,
                                        is_write,
                                    }
                                });
                        }
                        if eff.is_rwlock()
                            && is_write
                            && let Some(&ww_p) = res.rwlock_writer_waiting.get(&res_id)
                        {
                            res.parked_waiter_places
                                .entry((func.id, block.id, res_id))
                                .or_insert_with(|| {
                                    let p = net.add_place(
                                        format!(
                                            "parked_ww_u{}_r{}_bb{}",
                                            unit.index(),
                                            res_id.index(),
                                            block.id
                                        ),
                                        PlaceRoleKind::ParkedWaiter { unit, res: res_id },
                                        0,
                                        Some(1),
                                        *anchor,
                                    );
                                    ParkedWaiterMeta {
                                        func_id: func.id,
                                        bb: block.id,
                                        place: p,
                                        unit,
                                        res: res_id,
                                        waiters_pool: ww_p,
                                        alt_waiters_pool: None,
                                    }
                                });
                        }
                    }
                }
                CirTerminator::SemaphoreAcquire {
                    sem_key: _,
                    permit_key,
                    permits,
                    anchor,
                    ..
                } => {
                    let clamped_permits = (*permits).max(1);
                    if let Some((res_id, pool_place)) = res
                        .semaphore_permit_to_resource
                        .get(permit_key)
                        .map(|(r, p, _)| (*r, *p))
                    {
                        res.held_guard_places
                            .entry((func.id, *permit_key))
                            .or_insert_with(|| {
                                let p = net.add_place(
                                    format!(
                                        "held_sem_u{}_r{}_l{}",
                                        unit.index(),
                                        res_id.index(),
                                        permit_key.local
                                    ),
                                    PlaceRoleKind::HeldGuard { unit, res: res_id },
                                    0,
                                    Some(1),
                                    *anchor,
                                );
                                HeldGuardMeta {
                                    func_id: func.id,
                                    guard_key: *permit_key,
                                    place: p,
                                    unit,
                                    res: res_id,
                                    pool: pool_place,
                                    weight: clamped_permits,
                                    is_write: true,
                                }
                            });
                    }
                }
                CirTerminator::TokioNotifyWait {
                    notify_key,
                    anchor,
                    ..
                } => {
                    let candidates: Vec<(ResourceId, PlaceId, PlaceId, PlaceId)> =
                        if let Some(entry) = res.notify_to_resource.get(notify_key).copied() {
                            vec![entry]
                        } else {
                            let mut seen_res = FxHashSet::default();
                            let mut out = Vec::new();
                            for m in res.notify_lookup.find_matches(notify_key, &prog.pts) {
                                if seen_res.insert(m.0) {
                                    out.push(m);
                                    if out.len() >= 8 {
                                        break;
                                    }
                                }
                            }
                            out
                        };
                    for (res_id, waiters_p, _, woke_all_p) in candidates {
                        res.parked_waiter_places
                            .entry((func.id, block.id, res_id))
                            .or_insert_with(|| {
                                let p = net.add_place(
                                    format!(
                                        "parked_u{}_r{}_bb{}",
                                        unit.index(),
                                        res_id.index(),
                                        block.id
                                    ),
                                    PlaceRoleKind::ParkedWaiter { unit, res: res_id },
                                    0,
                                    Some(1),
                                    *anchor,
                                );
                                ParkedWaiterMeta {
                                    func_id: func.id,
                                    bb: block.id,
                                    place: p,
                                    unit,
                                    res: res_id,
                                    waiters_pool: waiters_p,
                                    alt_waiters_pool: Some(woke_all_p),
                                }
                            });
                    }
                }
                CirTerminator::BarrierWait {
                    barrier_key,
                    anchor,
                    ..
                } => {
                    let candidates: Vec<(ResourceId, PlaceId, PlaceId, u16)> =
                        if let Some(entry) = res.barrier_to_resource.get(barrier_key).copied() {
                            vec![entry]
                        } else {
                            let mut seen_res = FxHashSet::default();
                            let mut out = Vec::new();
                            for m in res.barrier_lookup.find_matches(barrier_key, &prog.pts) {
                                if seen_res.insert(m.0) {
                                    out.push(m);
                                    if out.len() >= 8 {
                                        break;
                                    }
                                }
                            }
                            out
                        };
                    for (res_id, arrived_p, released_p, _) in candidates {
                        res.parked_waiter_places
                            .entry((func.id, block.id, res_id))
                            .or_insert_with(|| {
                                let p = net.add_place(
                                    format!(
                                        "parked_bar_u{}_r{}_bb{}",
                                        unit.index(),
                                        res_id.index(),
                                        block.id
                                    ),
                                    PlaceRoleKind::ParkedWaiter { unit, res: res_id },
                                    0,
                                    Some(1),
                                    *anchor,
                                );
                                ParkedWaiterMeta {
                                    func_id: func.id,
                                    bb: block.id,
                                    place: p,
                                    unit,
                                    res: res_id,
                                    waiters_pool: arrived_p,
                                    alt_waiters_pool: Some(released_p),
                                }
                            });
                    }
                }
                _ => {}
            }
        }
    }
}

fn finalize_select_cancellations(
    net: &mut NetBuilder,
    res: &ResourceTable,
    pending: &[PendingSelectCancel],
) {
    if pending.is_empty() {
        return;
    }

    // Collect HeldGuard (including multi-target may-alias candidates) and ParkedWaiter items sorted deterministically.
    let mut all_held: Vec<HeldGuardMeta> = res.held_guard_places.values().cloned().collect();
    for (&(fid, gk), entries) in &res.multi_guard_held {
        if let Some(&(_, _, u)) = res.func_places.get(&fid)
            && res.cancellable_funcs.contains(&fid)
        {
            for &(res_id, pool, held_p, kind) in entries {
                let is_write = kind.is_write_or_exclusive();
                let weight = if kind.is_rwlock() && is_write {
                    net.places()
                        .get(pool.index())
                        .and_then(|p| p.capacity)
                        .unwrap_or(DEFAULT_RWLOCK_CAPACITY)
                } else {
                    1
                };
                all_held.push(HeldGuardMeta {
                    func_id: fid,
                    guard_key: gk,
                    place: held_p,
                    unit: u,
                    res: res_id,
                    pool,
                    weight,
                    is_write,
                });
            }
        }
    }
    for (&(fid, pk), entries) in &res.multi_permit_held {
        if let Some(&(_, _, u)) = res.func_places.get(&fid)
            && res.cancellable_funcs.contains(&fid)
        {
            for &(res_id, pool, held_p, permits) in entries {
                all_held.push(HeldGuardMeta {
                    func_id: fid,
                    guard_key: pk,
                    place: held_p,
                    unit: u,
                    res: res_id,
                    pool,
                    weight: permits,
                    is_write: true,
                });
            }
        }
    }
    all_held.sort_unstable_by_key(|h| h.place.0);

    let mut all_parked: Vec<ParkedWaiterMeta> = res.parked_waiter_places.values().cloned().collect();
    all_parked.sort_unstable_by_key(|w| w.place.0);

    // Phase A: compute transitive cancelled units, update `SelectWinCancel::cancelled_units`,
    // and build deterministic release/unpark chains for every `PendingSelectCancel`.
    let mut pending_resets: Vec<(TransId, FxHashSet<ExecUnitId>, &[PlaceId])> =
        Vec::with_capacity(pending.len());

    for item in pending {
        let closure_funcs = collect_transitive_callees(&item.cancelled_funcs, &res.func_callees);
        let mut cancelled_units = FxHashSet::default();
        for &fid in &closure_funcs {
            if let Some(&(_, _, u)) = res.func_places.get(&fid) {
                if u != item.parent_unit && item.win_unit != Some(u) {
                    cancelled_units.insert(u);
                }
            }
        }
        for &u in &item.cancelled_extra_units {
            if u != item.parent_unit && item.win_unit != Some(u) {
                cancelled_units.insert(u);
            }
        }

        // Propagate the full transitive cancelled unit set onto `SelectWinCancel` so
        // downstream `eval_ctx` detects `PN042` (`CancelSafetyViolation`) and clears
        // held locks on nested async callees as well as direct `select!` branches.
        let mut sorted_units: Vec<ExecUnitId> = cancelled_units.iter().copied().collect();
        sorted_units.sort_unstable();
        if let Some(tm) = net.transition_mut(item.win_t)
            && let SemanticAction::SelectWinCancel {
                cancelled_units: ref mut action_units,
                ..
            } = tm.action
        {
            *action_units = sorted_units;
        }

        let cancelled_held: Vec<&HeldGuardMeta> = all_held
            .iter()
            .filter(|h| closure_funcs.contains(&h.func_id) && cancelled_units.contains(&h.unit))
            .collect();
        let mut cancelled_parked: Vec<&ParkedWaiterMeta> = all_parked
            .iter()
            .filter(|w| closure_funcs.contains(&w.func_id) && cancelled_units.contains(&w.unit))
            .collect();
        for ep in &item.cancelled_extra_parked {
            if cancelled_units.contains(&ep.unit) {
                cancelled_parked.push(ep);
            }
        }

        pending_resets.push((
            item.win_t,
            cancelled_units,
            item.cancelled_synthetic_places.as_slice(),
        ));

        if cancelled_held.is_empty() && cancelled_parked.is_empty() {
            if let Some(dst) = item.target_bb_start {
                net.add_output(item.win_t, dst, 1);
            }
            continue;
        }

        let total_steps = cancelled_held.len() + cancelled_parked.len();
        let mut step_places = Vec::with_capacity(total_steps + 1);
        for k in 0..total_steps {
            let sp = net.add_place(
                format!("{}_cancel_step{}", item.label, k),
                PlaceRoleKind::Control(item.parent_unit),
                0,
                Some(1),
                item.anchor,
            );
            step_places.push(sp);
        }
        net.add_output(item.win_t, step_places[0], 1);

        let next_place_of = |step_idx: usize, places: &[PlaceId]| -> Option<PlaceId> {
            if step_idx + 1 < places.len() {
                Some(places[step_idx + 1])
            } else {
                item.target_bb_start
            }
        };

        let mut step_idx = 0usize;
        for hg in cancelled_held {
            let cur_p = step_places[step_idx];
            let next_p = next_place_of(step_idx, &step_places);

            let rel_t = net.add_transition(
                format!("{}_cancel_rel_{}", item.label, step_idx),
                Some(hg.unit),
                SemanticAction::Release {
                    unit: hg.unit,
                    res: hg.res,
                    is_write: hg.is_write,
                    is_cleanup: true,
                },
                item.anchor,
            );
            net.add_input(cur_p, rel_t, 1);
            net.add_input(hg.place, rel_t, 1);
            net.add_output(rel_t, hg.pool, hg.weight);
            if let Some(np) = next_p {
                net.add_output(rel_t, np, 1);
            }

            let skip_t = net.add_transition(
                format!("{}_cancel_rel_skip_{}", item.label, step_idx),
                Some(item.parent_unit),
                SemanticAction::NoopControl,
                item.anchor,
            );
            net.add_input(cur_p, skip_t, 1);
            net.add_arc(hg.place, skip_t, NetArcKind::Inhibitor(1));
            if let Some(np) = next_p {
                net.add_output(skip_t, np, 1);
            }

            step_idx += 1;
        }

        for pw in cancelled_parked {
            let cur_p = step_places[step_idx];
            let next_p = next_place_of(step_idx, &step_places);

            let unpark_t = net.add_transition(
                format!("{}_cancel_unpark_{}", item.label, step_idx),
                Some(item.parent_unit),
                SemanticAction::NoopControl,
                item.anchor,
            );
            net.add_input(cur_p, unpark_t, 1);
            net.add_input(pw.place, unpark_t, 1);
            net.add_input(pw.waiters_pool, unpark_t, 1);
            if let Some(np) = next_p {
                net.add_output(unpark_t, np, 1);
            }

            if let Some(alt_pool) = pw.alt_waiters_pool {
                let unpark_alt_t = net.add_transition(
                    format!("{}_cancel_unpark_alt_{}", item.label, step_idx),
                    Some(item.parent_unit),
                    SemanticAction::NoopControl,
                    item.anchor,
                );
                net.add_input(cur_p, unpark_alt_t, 1);
                net.add_input(pw.place, unpark_alt_t, 1);
                net.add_input(alt_pool, unpark_alt_t, 1);
                if let Some(np) = next_p {
                    net.add_output(unpark_alt_t, np, 1);
                }
            }

            let skip_t = net.add_transition(
                format!("{}_cancel_unpark_skip_{}", item.label, step_idx),
                Some(item.parent_unit),
                SemanticAction::NoopControl,
                item.anchor,
            );
            net.add_input(cur_p, skip_t, 1);
            net.add_arc(pw.place, skip_t, NetArcKind::Inhibitor(1));
            if let Some(np) = next_p {
                net.add_output(skip_t, np, 1);
            }

            step_idx += 1;
        }
    }

    // Phase B: attach `Reset` arcs after ALL cancellation chains (and Pass 4a timer-yield
    // `ContendWait` places) exist so both `_contend_yield_wait` places and nested inner
    // `select!` `cancel_step*` places of cancelled units are cleanly reset on win.
    // `HeldGuard` and `ParkedWaiter` are deliberately excluded so the release chain can
    // inspect them and return held tokens to `ResourcePool`.
    for (win_t, cancelled_units, synthetic_places) in pending_resets {
        let mut pc_to_reset: Vec<PlaceId> = Vec::new();
        for p in net.places() {
            match p.role {
                PlaceRoleKind::FuncStart(u)
                | PlaceRoleKind::FuncEnd(u)
                | PlaceRoleKind::Control(u)
                | PlaceRoleKind::ContendWait { unit: u, .. }
                | PlaceRoleKind::ParkWait { unit: u, .. }
                | PlaceRoleKind::UncommittedEffect { unit: u, .. }
                    if cancelled_units.contains(&u) =>
                {
                    pc_to_reset.push(p.id);
                }
                _ => {}
            }
        }
        for &sp in synthetic_places {
            if !pc_to_reset.contains(&sp) {
                pc_to_reset.push(sp);
            }
        }
        for p_id in pc_to_reset {
            net.add_arc(p_id, win_t, NetArcKind::Reset);
        }
    }
}

fn prepare_timer_epoch_places(
    prog: &CirProgram,
    net: &mut NetBuilder,
    res: &mut ResourceTable,
    opts: &LowerOptions,
) {
    if !opts.timer_ordering {
        return;
    }

    for func in &prog.funcs {
        let Some(&(_, _, unit)) = res.func_places.get(&func.id) else {
            continue;
        };
        let block_by_id: FxHashMap<u32, usize> = func
            .blocks
            .iter()
            .enumerate()
            .map(|(idx, b)| (b.id, idx))
            .collect();

        for block in &func.blocks {
            if block.is_cleanup && !opts.model_unwind_cleanup {
                continue;
            }
            match &block.term {
                CirTerminator::AsyncTimerWait {
                    duration_ns: Some(epoch_ns),
                    anchor,
                    ..
                } => {
                    let place = net.add_place(
                        format!("timer_u{}_bb{}_{}ns", unit.index(), block.id, epoch_ns),
                        PlaceRoleKind::TimerEpoch(unit),
                        0,
                        Some(1),
                        *anchor,
                    );
                    res.timer_site_places.insert(
                        (unit, block.id, None),
                        TimerEpochSite {
                            unit,
                            epoch_ns: *epoch_ns,
                            place,
                        },
                    );
                }
                CirTerminator::AsyncCombinator {
                    branches, anchor, ..
                } => {
                    for (bi, br) in branches.iter().enumerate() {
                        if let CirSelectBranch::Timer {
                            duration_ns: Some(epoch_ns),
                        } = br
                        {
                            let place = net.add_place(
                                format!(
                                    "timer_u{}_bb{}_br{}_{}ns",
                                    unit.index(),
                                    block.id,
                                    bi,
                                    epoch_ns
                                ),
                                PlaceRoleKind::TimerEpoch(unit),
                                0,
                                Some(1),
                                *anchor,
                            );
                            res.timer_site_places.insert(
                                (unit, block.id, Some(bi)),
                                TimerEpochSite {
                                    unit,
                                    epoch_ns: *epoch_ns,
                                    place,
                                },
                            );
                        }
                    }
                }
                _ => {}
            }
        }

        // Detect deterministic linear entry timer (`bb0 -> ... -> AsyncTimerWait(Some(d))`)
        // so `Spawn`/`fork_t` can arm the child's leading timer atomically at creation.
        if let Some(&start_idx) = block_by_id.get(&0) {
            let mut cur_idx = Some(start_idx);
            let mut visited = FxHashSet::default();
            while let Some(bi) = cur_idx {
                let b = &func.blocks[bi];
                if !visited.insert(b.id) {
                    break;
                }
                match &b.term {
                    CirTerminator::AsyncTimerWait {
                        duration_ns: Some(epoch_ns),
                        ..
                    } => {
                        if let Some(site) = res.timer_site_places.get(&(unit, b.id, None)) {
                            res.unit_leading_timer
                                .insert(unit, (b.id, *epoch_ns, site.place));
                        }
                        break;
                    }
                    CirTerminator::Goto { target } => {
                        cur_idx = block_by_id.get(target).copied();
                    }
                    CirTerminator::Switch {
                        targets,
                        is_coroutine_entry_dispatch: true,
                        ..
                    } => {
                        cur_idx = targets.first().and_then(|t| block_by_id.get(t).copied());
                    }
                    CirTerminator::Fallthrough { target: Some(t), .. }
                    | CirTerminator::Drop {
                        target: Some(t), ..
                    } => {
                        cur_idx = block_by_id.get(t).copied();
                    }
                    CirTerminator::Call {
                        callee_funcs,
                        target: Some(t),
                        ..
                    } if callee_funcs.iter().all(|fid| {
                        // Do not step through summarized non-Pure helpers (`InlineLeaf`,
                        // `InlineGraph`, `OpaqueWrapper`), which may acquire locks or run
                        // observable operations before reaching the timer.
                        !res.func_places.contains_key(fid)
                            && matches!(res.func_summaries.get(fid), None | Some(FuncSummary::Pure))
                    }) =>
                    {
                        cur_idx = block_by_id.get(t).copied();
                    }
                    _ => break,
                }
            }
        }
    }
}

fn finalize_timer_ordering(
    net: &mut NetBuilder,
    res: &ResourceTable,
    opts: &LowerOptions,
    pending_select_cancels: &[PendingSelectCancel],
    pending_timer_waits: &[PendingTimerWait],
    pending_contend_yields: &[PendingContendYield],
    pending_timer_urgency_resets: &[(ExecUnitId, TransId)],
) {
    if !opts.timer_ordering || res.timer_site_places.is_empty() {
        return;
    }

    let mut sites_by_unit: FxHashMap<ExecUnitId, Vec<PlaceId>> = FxHashMap::default();
    let mut all_sites: Vec<TimerEpochSite> = Vec::with_capacity(res.timer_site_places.len());
    for site in res.timer_site_places.values() {
        sites_by_unit
            .entry(site.unit)
            .or_default()
            .push(site.place);
        all_sites.push(site.clone());
    }
    all_sites.sort_unstable_by_key(|s| s.place.0);

    // 1. TimerWait clears other epochs of self unit; TimerWake is inhibited by any strictly
    // earlier armed epoch of another unit.
    for ptw in pending_timer_waits {
        if let Some(unit_sites) = sites_by_unit.get(&ptw.unit) {
            for &other_p in unit_sites {
                if other_p != ptw.site_place {
                    net.add_arc(other_p, ptw.wait_t, NetArcKind::Reset);
                    if let Some(arm_t) = ptw.wait_arm_t {
                        net.add_arc(other_p, arm_t, NetArcKind::Reset);
                    }
                }
            }
        }
        for site in &all_sites {
            if site.unit != ptw.unit && site.epoch_ns < ptw.epoch_ns {
                net.add_arc(site.place, ptw.wake_t, NetArcKind::Inhibitor(1));
            }
        }
    }

    // 2. Urgency-releasing transitions reset all TimerEpoch places owned by that unit.
    let reset_actions: Vec<(ExecUnitId, TransId)> = net
        .transitions()
        .iter()
        .filter_map(|t| match &t.action {
            SemanticAction::FuncReturn { unit }
            | SemanticAction::UnwindPanic { unit }
            | SemanticAction::WaitPark { unit, .. }
            | SemanticAction::Join { waiter: unit, .. } => Some((*unit, t.id)),
            _ => None,
        })
        .collect();
    for (u, tid) in reset_actions
        .into_iter()
        .chain(pending_timer_urgency_resets.iter().copied())
    {
        if let Some(unit_sites) = sites_by_unit.get(&u) {
            for &ep in unit_sites {
                net.add_arc(ep, tid, NetArcKind::Reset);
            }
        }
    }

    // 3. `select!` winning transitions also reset TimerEpoch places of cancelled branches.
    for item in pending_select_cancels {
        let closure_funcs = collect_transitive_callees(&item.cancelled_funcs, &res.func_callees);
        for &fid in &closure_funcs {
            if let Some(&(_, _, cu)) = res.func_places.get(&fid)
                && cu != item.parent_unit
                && item.win_unit != Some(cu)
                && let Some(unit_sites) = sites_by_unit.get(&cu)
            {
                for &ep in unit_sites {
                    net.add_arc(ep, item.win_t, NetArcKind::Reset);
                }
            }
        }
        for &cu in &item.cancelled_extra_units {
            if cu != item.parent_unit
                && item.win_unit != Some(cu)
                && let Some(unit_sites) = sites_by_unit.get(&cu)
            {
                for &ep in unit_sites {
                    net.add_arc(ep, item.win_t, NetArcKind::Reset);
                }
            }
        }
    }

    // 4. Contended lock/semaphore acquisition yields timer urgency when pool < weight.
    for pcy in pending_contend_yields {
        let Some(unit_sites) = sites_by_unit.get(&pcy.unit) else {
            continue;
        };
        let parked_p = net.add_place(
            format!("{}_contend_yield_wait", pcy.label),
            PlaceRoleKind::ContendWait {
                unit: pcy.unit,
                res: pcy.res,
            },
            0,
            Some(1),
            pcy.anchor,
        );
        let yield_t = net.add_transition(
            format!("{}_contend_yield_t", pcy.label),
            Some(pcy.unit),
            SemanticAction::NoopControl,
            pcy.anchor,
        );
        net.add_input(pcy.wait_p, yield_t, 1);
        net.add_arc(pcy.pool_place, yield_t, NetArcKind::Inhibitor(pcy.weight));
        for &ep in unit_sites {
            net.add_arc(ep, yield_t, NetArcKind::Reset);
        }
        net.add_output(yield_t, parked_p, 1);

        let enter2_t = net.add_transition(
            format!("{}_contend_enter2", pcy.label),
            Some(pcy.unit),
            pcy.enter_action.clone(),
            pcy.anchor,
        );
        net.add_input(parked_p, enter2_t, 1);
        net.add_input(pcy.pool_place, enter2_t, pcy.weight);
        if let Some(ww_p) = pcy.writer_waiting_in {
            net.add_input(ww_p, enter2_t, 1);
        }
        if let Some(pw_p) = pcy.parked_waiter_in {
            net.add_input(pw_p, enter2_t, 1);
        }
        if let Some(ww_p) = pcy.writer_waiting_inhibitor {
            net.add_arc(ww_p, enter2_t, NetArcKind::Inhibitor(1));
        }
        if let Some(hg_p) = pcy.held_guard {
            net.add_output(enter2_t, hg_p, 1);
        }
        if let Some(dst) = pcy.target_bb_start {
            net.add_output(enter2_t, dst, 1);
        }
    }
}

fn lower_default_terminator(
    ctx: &mut LoweringCtx<'_>,
    bb: u32,
    bb_last: PlaceId,
    _func_end: PlaceId,
    term: &CirTerminator,
) {
    let fn_name = ctx.func_label().to_string();
    match term {
        CirTerminator::Goto { target } => {
            if let Some(dst) = ctx.bb_start_of(*target) {
                let t = ctx.net.add_transition(
                    format!("{fn_name}_bb{bb}_goto"),
                    Some(ctx.unit),
                    SemanticAction::NoopControl,
                    SourceAnchorId::NONE,
                );
                ctx.net.add_input(bb_last, t, 1);
                ctx.net.add_output(t, dst, 1);
            } else if let Some(sink) = ctx
                .res
                .func_unwind_ends
                .get(&ctx.func.id)
                .copied()
                .or(ctx.res.unwind_sink)
            {
                let t = ctx.net.add_transition(
                    format!("{fn_name}_bb{bb}_panic_goto"),
                    Some(ctx.unit),
                    SemanticAction::UnwindPanic { unit: ctx.unit },
                    SourceAnchorId::NONE,
                );
                ctx.net.add_input(bb_last, t, 1);
                ctx.net.add_output(t, sink, 1);
            }
        }
        CirTerminator::Switch {
            targets,
            is_coroutine_entry_dispatch,
            predicate_guard,
        } => {
            for (idx, &target) in targets.iter().enumerate() {
                if *is_coroutine_entry_dispatch && idx > 0 {
                    break;
                }
                if let Some(dst) = ctx.bb_start_of(target) {
                    let t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_sw{idx}"),
                        Some(ctx.unit),
                        SemanticAction::NoopControl,
                        SourceAnchorId::NONE,
                    );
                    ctx.net.add_input(bb_last, t, 1);
                    if let Some((pred_id, variants)) = predicate_guard
                        && let Some(Some(v)) = variants.get(idx).copied()
                    {
                        if let Some(&pred_p) = ctx.predicate_places.get(&(*pred_id, v)) {
                            // Active predicate: structurally guarded via `PredicateFlag` Read(1).
                            ctx.net.add_arc(pred_p, t, NetArcKind::Read(1));
                        } else {
                            // Inactive lazy predicate: emit `PredGuard` tag for CEGAR feasibility
                            // checks, matching `lower_predicate_stmt`'s inactive `PredAssign` tags.
                            ctx.net.add_transition_tag(
                                t,
                                pn_ir::CirTraceTag::PredGuard {
                                    func_id: ctx.func.id,
                                    pred_id: *pred_id,
                                    variant: v,
                                },
                            );
                        }
                    }
                    ctx.net.add_output(t, dst, 1);
                }
            }
        }
        CirTerminator::Return {
            is_poll_pending,
            suspend_resume_bb,
            anchor,
        } => {
            if *is_poll_pending {
                if let Some(cont) = suspend_resume_bb.and_then(|b| ctx.bb_start_of(b)) {
                    let susp_t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_suspend"),
                        Some(ctx.unit),
                        SemanticAction::SuspendAwait { unit: ctx.unit },
                        *anchor,
                    );
                    let susp_p = ctx.add_control_place(format!("{fn_name}_bb{bb}_park"), *anchor);
                    let res_t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_resume"),
                        Some(ctx.unit),
                        SemanticAction::ResumeAwait { unit: ctx.unit },
                        *anchor,
                    );
                    ctx.net.add_input(bb_last, susp_t, 1);
                    ctx.net.add_output(susp_t, susp_p, 1);
                    ctx.net.add_input(susp_p, res_t, 1);
                    ctx.net.add_output(res_t, cont, 1);
                }
                return;
            }
            let (join_p, _) = ctx.ensure_return_exit(*anchor);
            let arm_t = ctx.net.add_transition(
                format!("{fn_name}_bb{bb}_return_arm"),
                Some(ctx.unit),
                SemanticAction::NoopControl,
                *anchor,
            );
            ctx.net.add_input(bb_last, arm_t, 1);
            ctx.net.add_output(arm_t, join_p, 1);
        }
        CirTerminator::Call {
            callee_funcs,
            callee_name,
            target,
            unwind,
            anchor,
        } => {
            if callee_funcs.len() == 1
                && let Some(summary) = ctx.res.func_summaries.get(&callee_funcs[0]).cloned()
            {
                match summary {
                    FuncSummary::Pure => {
                        let t = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_pure_call"),
                            Some(ctx.unit),
                            SemanticAction::NoopControl,
                            *anchor,
                        );
                        ctx.net.add_input(bb_last, t, 1);
                        ctx.connect_to_target(t, *target);
                        return;
                    }
                    FuncSummary::OpaqueWrapper { opaque_callees } => {
                        for sym in opaque_callees {
                            let cname = ctx.db.resolve(sym).to_string();
                            if !cname.is_empty() {
                                ctx.db.push_warning(
                                    pn_ir::ApproximationWarning::OpaqueCalleeSkipped {
                                        callee: cname,
                                    },
                                );
                            }
                        }
                        let t = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_opaque_wrapper_call"),
                            Some(ctx.unit),
                            SemanticAction::NoopControl,
                            *anchor,
                        );
                        ctx.net.add_input(bb_last, t, 1);
                        ctx.connect_to_target(t, *target);
                        return;
                    }
                    FuncSummary::InlineLeaf { steps } => {
                        lower_inline_summary(ctx, bb, bb_last, &steps, *target, *anchor);
                        return;
                    }
                    FuncSummary::InlineGraph {
                        entry,
                        nodes,
                        opaque_callees,
                    } => {
                        lower_inline_graph(
                            ctx,
                            bb,
                            bb_last,
                            entry,
                            &nodes,
                            &opaque_callees,
                            *target,
                            *anchor,
                        );
                        return;
                    }
                }
            }
            let resolved: Vec<(u32, PlaceId, PlaceId)> = callee_funcs
                .iter()
                .filter_map(|&fid| ctx.res.func_places.get(&fid).map(|&(cs, ce, _)| (fid, cs, ce)))
                .collect();
            if !resolved.is_empty() {
                for (ci, (fid, c_start, c_end)) in resolved.into_iter().enumerate() {
                    let (enter_t, wait_p, ret_t) = ctx.add_wait_ret_subnet(
                        &format!("{fn_name}_bb{bb}_call{ci}"),
                        bb_last,
                        SemanticAction::NoopControl,
                        SemanticAction::NoopControl,
                        *anchor,
                        None,
                        None,
                    );
                    ctx.net.add_output(enter_t, c_start, 1);
                    ctx.net.add_input(c_end, ret_t, 1);
                    ctx.connect_to_target(ret_t, *target);
                    if let Some(&c_unwind_end) = ctx.res.func_unwind_ends.get(&fid)
                        && let Some(udst) = unwind
                            .and_then(|ub| ctx.bb_start_of(ub))
                            .or_else(|| ctx.res.func_unwind_ends.get(&ctx.func.id).copied())
                            .or(ctx.res.unwind_sink)
                    {
                        let ut = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_call{ci}_unwind"),
                            Some(ctx.unit),
                            SemanticAction::UnwindPanic { unit: ctx.unit },
                            *anchor,
                        );
                        ctx.net.add_input(wait_p, ut, 1);
                        ctx.net.add_input(c_unwind_end, ut, 1);
                        ctx.net.add_output(ut, udst, 1);
                    }
                }
                return;
            }
            let cname = ctx.db.resolve(*callee_name).to_string();
            if !callee_funcs.is_empty()
                || (!cname.is_empty()
                    && !cname.starts_with("core::")
                    && !cname.starts_with("alloc::")
                    && !cname.starts_with("std::"))
            {
                ctx.db
                    .push_warning(pn_ir::ApproximationWarning::OpaqueCalleeSkipped {
                        callee: if cname.is_empty() {
                            format!("{fn_name}@bb{bb}")
                        } else {
                            cname
                        },
                    });
            }
            let t = ctx.net.add_transition(
                format!("{fn_name}_bb{bb}_opaque_call"),
                Some(ctx.unit),
                SemanticAction::NoopControl,
                *anchor,
            );
            ctx.net.add_input(bb_last, t, 1);
            ctx.connect_to_target(t, *target);
        }
        CirTerminator::Drop { target, anchor, .. } => {
            let t = ctx.net.add_transition(
                format!("{fn_name}_bb{bb}_drop"),
                Some(ctx.unit),
                SemanticAction::NoopControl,
                *anchor,
            );
            ctx.net.add_input(bb_last, t, 1);
            ctx.connect_to_target(t, *target);
        }
        CirTerminator::DropGlueCall {
            callee_funcs,
            target,
            unwind,
            anchor,
            ..
        } => {
            if callee_funcs.is_empty() {
                let t = ctx.net.add_transition(
                    format!("{fn_name}_bb{bb}_drop_glue_empty"),
                    Some(ctx.unit),
                    SemanticAction::NoopControl,
                    *anchor,
                );
                ctx.net.add_input(bb_last, t, 1);
                ctx.connect_to_target(t, *target);
                return;
            }
            let mut cur_place = bb_last;
            for (step, &callee_func) in callee_funcs.iter().enumerate() {
                let is_last = step + 1 == callee_funcs.len();
                let step_t = if let Some(&(c_start, c_end, _)) = ctx.res.func_places.get(&callee_func)
                {
                    let (enter_t, wait_p, ret_t) = ctx.add_wait_ret_subnet(
                        &format!("{fn_name}_bb{bb}_drop_glue_{step}"),
                        cur_place,
                        SemanticAction::NoopControl,
                        SemanticAction::NoopControl,
                        *anchor,
                        None,
                        None,
                    );
                    ctx.net.add_output(enter_t, c_start, 1);
                    ctx.net.add_input(c_end, ret_t, 1);
                    if let Some(&c_unwind_end) = ctx.res.func_unwind_ends.get(&callee_func)
                        && let Some(udst) = unwind
                            .and_then(|ub| ctx.bb_start_of(ub))
                            .or_else(|| ctx.res.func_unwind_ends.get(&ctx.func.id).copied())
                            .or(ctx.res.unwind_sink)
                    {
                        let ut = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_drop_glue_{step}_unwind"),
                            Some(ctx.unit),
                            SemanticAction::UnwindPanic { unit: ctx.unit },
                            *anchor,
                        );
                        ctx.net.add_input(wait_p, ut, 1);
                        ctx.net.add_input(c_unwind_end, ut, 1);
                        ctx.net.add_output(ut, udst, 1);
                    }
                    ret_t
                } else {
                    let callee = ctx
                        .prog
                        .func(callee_func)
                        .map(|f| ctx.db.resolve(f.def_path).to_string())
                        .unwrap_or_else(|| format!("func#{callee_func}"));
                    ctx.db
                        .push_warning(pn_ir::ApproximationWarning::OpaqueCalleeSkipped { callee });
                    let t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_drop_glue_opaque_{step}"),
                        Some(ctx.unit),
                        SemanticAction::NoopControl,
                        *anchor,
                    );
                    ctx.net.add_input(cur_place, t, 1);
                    t
                };
                if is_last {
                    ctx.connect_to_target(step_t, *target);
                } else {
                    let next_p = ctx.add_control_place(
                        format!("{fn_name}_bb{bb}_drop_glue_step{step}"),
                        *anchor,
                    );
                    ctx.net.add_output(step_t, next_p, 1);
                    cur_place = next_p;
                }
            }
        }
        CirTerminator::Fallthrough { target, label } => {
            let t = ctx.net.add_transition(
                format!("{fn_name}_bb{bb}_{label}"),
                Some(ctx.unit),
                SemanticAction::NoopControl,
                SourceAnchorId::NONE,
            );
            ctx.net.add_input(bb_last, t, 1);
            ctx.connect_to_target(t, *target);
        }
        CirTerminator::Unwind {
            cleanup_target,
            anchor,
        } => {
            if let Some(dst) = cleanup_target.and_then(|b| ctx.bb_start_of(b)) {
                let t = ctx.net.add_transition(
                    format!("{fn_name}_bb{bb}_cleanup"),
                    Some(ctx.unit),
                    SemanticAction::UnwindPanic { unit: ctx.unit },
                    *anchor,
                );
                ctx.net.add_input(bb_last, t, 1);
                ctx.net.add_output(t, dst, 1);
            } else if let Some(sink) = ctx
                .res
                .func_unwind_ends
                .get(&ctx.func.id)
                .copied()
                .or(ctx.res.unwind_sink)
            {
                let t = ctx.net.add_transition(
                    format!("{fn_name}_bb{bb}_unwind"),
                    Some(ctx.unit),
                    SemanticAction::UnwindPanic { unit: ctx.unit },
                    *anchor,
                );
                ctx.net.add_input(bb_last, t, 1);
                ctx.net.add_output(t, sink, 1);
            }
        }
        CirTerminator::Panic { unwind, anchor } => {
            if let Some(dst) = unwind
                .and_then(|b| ctx.bb_start_of(b))
                .or_else(|| ctx.res.func_unwind_ends.get(&ctx.func.id).copied())
                .or(ctx.res.unwind_sink)
            {
                let t = ctx.net.add_transition(
                    format!("{fn_name}_bb{bb}_term"),
                    Some(ctx.unit),
                    SemanticAction::UnwindPanic { unit: ctx.unit },
                    *anchor,
                );
                ctx.net.add_input(bb_last, t, 1);
                ctx.net.add_output(t, dst, 1);
            }
        }
        CirTerminator::Terminal { .. } => {}
        other => {
            let (kind_name, target) = match other {
                CirTerminator::LockAcquire { target, .. } => ("LockAcquire", *target),
                CirTerminator::LockRelease { target, .. } => ("LockRelease", *target),
                CirTerminator::CondvarWait { target, .. } => ("CondvarWait", *target),
                CirTerminator::CondvarNotify { target, .. } => ("CondvarNotify", *target),
                CirTerminator::TokioNotifyWait { target, .. } => ("TokioNotifyWait", *target),
                CirTerminator::TokioNotifySignal { target, .. } => ("TokioNotifySignal", *target),
                CirTerminator::SemaphoreAcquire { target, .. } => ("SemaphoreAcquire", *target),
                CirTerminator::SemaphoreRelease { target, .. } => ("SemaphoreRelease", *target),
                CirTerminator::ChannelSend { target, .. } => ("ChannelSend", *target),
                CirTerminator::ChannelRecv { target, .. } => ("ChannelRecv", *target),
                CirTerminator::ChannelClose { target, .. } => ("ChannelClose", *target),
                CirTerminator::ChannelClone { target, .. } => ("ChannelClone", *target),
                CirTerminator::BarrierWait { target, .. } => ("BarrierWait", *target),
                CirTerminator::OnceCall { target, .. } => ("OnceCall", *target),
                CirTerminator::AtomicAccess { target, .. } => ("AtomicAccess", *target),
                CirTerminator::Spawn { target, .. } => ("Spawn", *target),
                CirTerminator::Join { target, .. } => ("Join", *target),
                CirTerminator::RayonJoin { target, .. } => ("RayonJoin", *target),
                CirTerminator::AsyncCombinator { target, .. } => ("AsyncCombinator", *target),
                CirTerminator::CoroutineDrop { .. } => ("CoroutineDrop", None),
                CirTerminator::DropGlueCall { target, .. } => ("DropGlueCall", *target),
                CirTerminator::AsyncTimerWait { target, .. } => ("AsyncTimerWait", *target),
                CirTerminator::AsyncTimeout { target, .. } => ("AsyncTimeout", *target),
                CirTerminator::CancelUnsafeOp { target, .. } => ("CancelUnsafeOp", *target),
                CirTerminator::BlockingSyscall { target, .. } => ("BlockingSyscall", *target),
                _ => ("Unknown", None),
            };
            ctx.db
                .push_warning(pn_ir::ApproximationWarning::UnresolvedPrimitiveFallback {
                    func_name: fn_name.clone(),
                    bb,
                    terminator: kind_name.to_string(),
                });
            if target.is_some() {
                let t = ctx.net.add_transition(
                    format!("{fn_name}_bb{bb}_fallback"),
                    Some(ctx.unit),
                    SemanticAction::NoopControl,
                    SourceAnchorId::NONE,
                );
                ctx.net.add_input(bb_last, t, 1);
                ctx.connect_to_target(t, target);
            }
        }
    }
}

fn lower_predicate_stmt(
    ctx: &mut LoweringCtx<'_>,
    fn_name: &str,
    bb: u32,
    op_idx: usize,
    op: &CirStmtOp,
) -> bool {
    let CirStmtOp::PredicateAssign {
        pred_id,
        variant,
        anchor,
    } = op
    else {
        return false;
    };
    let Some(&k) = ctx.predicate_variants.get(pred_id) else {
        // Inactive lazy predicate: emit a tagged NoopControl transition so CEGAR can
        // track feasibility conflicts along witness traces.
        let cur_pc = ctx.bb_last[&bb];
        let next_pc = ctx.add_control_place(
            format!("{fn_name}_bb{bb}_lazy_pred{pred_id}_op{op_idx}"),
            *anchor,
        );
        let t = ctx.net.add_transition(
            format!("{fn_name}_bb{bb}_lazy_pred{pred_id}_{op_idx}"),
            Some(ctx.unit),
            SemanticAction::NoopControl,
            *anchor,
        );
        ctx.net.add_transition_tag(
            t,
            pn_ir::CirTraceTag::PredAssign {
                func_id: ctx.func.id,
                pred_id: *pred_id,
                variant: *variant,
            },
        );
        ctx.net.add_input(cur_pc, t, 1);
        ctx.net.add_output(t, next_pc, 1);
        ctx.bb_last.insert(bb, next_pc);
        return true;
    };
    let cur_pc = ctx.bb_last[&bb];
    let next_pc = ctx.add_control_place(
        format!("{fn_name}_bb{bb}_pred{pred_id}_op{op_idx}"),
        *anchor,
    );
    let new_variants: Vec<u8> = match variant {
        Some(v) if *v < k => vec![*v],
        _ => (0..k).collect(),
    };
    for old_v in 0..k {
        let Some(&p_old) = ctx.predicate_places.get(&(*pred_id, old_v)) else {
            continue;
        };
        for &new_v in &new_variants {
            let Some(&p_new) = ctx.predicate_places.get(&(*pred_id, new_v)) else {
                continue;
            };
            let t = ctx.net.add_transition(
                format!("{fn_name}_bb{bb}_pred{pred_id}_{op_idx}_{old_v}_to_{new_v}"),
                Some(ctx.unit),
                SemanticAction::NoopControl,
                *anchor,
            );
            ctx.net.add_input(cur_pc, t, 1);
            ctx.net.add_input(p_old, t, 1);
            ctx.net.add_output(t, next_pc, 1);
            ctx.net.add_output(t, p_new, 1);
        }
    }
    ctx.bb_last.insert(bb, next_pc);
    true
}

fn lower_inline_summary(
    ctx: &mut LoweringCtx<'_>,
    bb: u32,
    bb_last: PlaceId,
    steps: &[SummaryStep],
    target: Option<u32>,
    call_anchor: SourceAnchorId,
) {
    let mut cur_pc = bb_last;
    let fn_name = ctx.func_label().to_string();

    for (si, step) in steps.iter().enumerate() {
        let is_last = si + 1 == steps.len();
        match step {
            SummaryStep::SharedMem { events, anchor } => {
                let old_last = ctx.bb_last.insert(bb, cur_pc);
                let model = shared_mem::SharedMemModel;
                for &(alias, is_write, ty_name, ev_bb, ev_anchor) in events {
                    let op = CirStmtOp::SharedMemAccess {
                        alias,
                        is_write,
                        ty_name,
                        bb: ev_bb,
                        anchor: ev_anchor,
                    };
                    model.lower_stmt(ctx, bb, &op);
                }
                shared_mem::flush_block_shared_ops(ctx, bb, *anchor);
                cur_pc = ctx.bb_last[&bb];
                if let Some(prev) = old_last {
                    ctx.bb_last.insert(bb, prev);
                } else {
                    ctx.bb_last.remove(&bb);
                }
                if is_last {
                    let t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_inline_done{si}"),
                        Some(ctx.unit),
                        SemanticAction::NoopControl,
                        call_anchor,
                    );
                    ctx.net.add_input(cur_pc, t, 1);
                    ctx.connect_to_target(t, target);
                }
            }
            SummaryStep::LockAcquire { anchor, .. } | SummaryStep::LockRelease { anchor, .. } => {
                let (next_pc, synth_id, step_target) = if is_last {
                    (None, None, target)
                } else {
                    let np = ctx.add_control_place(
                        format!("{fn_name}_bb{bb}_inline{si}"),
                        *anchor,
                    );
                    let sid = u32::MAX - 1 - (si as u32);
                    ctx.bb_start.insert(sid, np);
                    (Some(np), Some(sid), Some(sid))
                };

                let term = match step {
                    SummaryStep::LockAcquire {
                        kind,
                        guard_key,
                        receiver_key,
                        anchor,
                    } => CirTerminator::LockAcquire {
                        kind: *kind,
                        guard_key: *guard_key,
                        receiver_key: *receiver_key,
                        target: step_target,
                        unwind: None,
                        anchor: *anchor,
                    },
                    SummaryStep::LockRelease {
                        kind,
                        guard_key,
                        anchor,
                    } => CirTerminator::LockRelease {
                        guard_key: *guard_key,
                        kind: *kind,
                        target: step_target,
                        is_cleanup: false,
                        anchor: *anchor,
                    },
                    _ => unreachable!(),
                };

                let model = sync_locks::SyncLockModel;
                if !model.lower_term(ctx, bb, cur_pc, &term) {
                    let t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_inline_noop{si}"),
                        Some(ctx.unit),
                        SemanticAction::NoopControl,
                        *anchor,
                    );
                    ctx.net.add_input(cur_pc, t, 1);
                    ctx.connect_to_target(t, step_target);
                }

                if let Some(sid) = synth_id {
                    ctx.bb_start.remove(&sid);
                }
                if let Some(np) = next_pc {
                    cur_pc = np;
                }
            }
            SummaryStep::AtomicAccess {
                atomic_key,
                op,
                ord,
                anchor,
            } => {
                let (next_pc, synth_id, step_target) = if is_last {
                    (None, None, target)
                } else {
                    let np = ctx.add_control_place(
                        format!("{fn_name}_bb{bb}_inline{si}"),
                        *anchor,
                    );
                    let sid = u32::MAX - 1 - (si as u32);
                    ctx.bb_start.insert(sid, np);
                    (Some(np), Some(sid), Some(sid))
                };

                let term = CirTerminator::AtomicAccess {
                    atomic_key: *atomic_key,
                    op: *op,
                    ord: *ord,
                    target: step_target,
                    anchor: *anchor,
                };
                let model = atomics::AtomicModel;
                if !model.lower_term(ctx, bb, cur_pc, &term) {
                    let t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_inline_noop{si}"),
                        Some(ctx.unit),
                        SemanticAction::NoopControl,
                        *anchor,
                    );
                    ctx.net.add_input(cur_pc, t, 1);
                    ctx.connect_to_target(t, step_target);
                }

                if let Some(sid) = synth_id {
                    ctx.bb_start.remove(&sid);
                }
                if let Some(np) = next_pc {
                    cur_pc = np;
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_inline_graph(
    ctx: &mut LoweringCtx<'_>,
    bb: u32,
    bb_last: PlaceId,
    entry: u32,
    nodes: &[InlineNode],
    opaque_callees: &[pn_ir::Spur],
    target: Option<u32>,
    call_anchor: SourceAnchorId,
) {
    for &sym in opaque_callees {
        let cname = ctx.db.resolve(sym).to_string();
        if !cname.is_empty() {
            ctx.db
                .push_warning(pn_ir::ApproximationWarning::OpaqueCalleeSkipped { callee: cname });
        }
    }

    let fn_name = ctx.func_label().to_string();
    let synth_id = |nid: u32| -> u32 { u32::MAX - 1024 - nid };

    let mut node_places: FxHashMap<u32, PlaceId> = FxHashMap::default();
    let mut inserted_sids: Vec<u32> = Vec::with_capacity(nodes.len());

    for node in nodes {
        if matches!(node.term, InlineTerm::Unreachable) {
            continue;
        }
        let place = if node.id == entry {
            bb_last
        } else {
            ctx.add_control_place(format!("{fn_name}_bb{bb}_ingraph_{}", node.id), node.anchor)
        };
        node_places.insert(node.id, place);
        let sid = synth_id(node.id);
        ctx.bb_start.insert(sid, place);
        inserted_sids.push(sid);
    }

    let mut sub_bb_seq: u32 = 0;
    for node in nodes {
        if matches!(node.term, InlineTerm::Unreachable) {
            continue;
        }
        let Some(&node_pc) = node_places.get(&node.id) else {
            continue;
        };
        sub_bb_seq += 1;
        let step_bb = bb.saturating_mul(1000).saturating_add(sub_bb_seq);
        let mut cur_pc = node_pc;

        if !node.shared_events.is_empty() {
            let old_last = ctx.bb_last.insert(step_bb, cur_pc);
            let model = shared_mem::SharedMemModel;
            for &(alias, is_write, ty_name, ev_bb, ev_anchor) in &node.shared_events {
                let op = CirStmtOp::SharedMemAccess {
                    alias,
                    is_write,
                    ty_name,
                    bb: ev_bb,
                    anchor: ev_anchor,
                };
                model.lower_stmt(ctx, step_bb, &op);
            }
            shared_mem::flush_block_shared_ops(ctx, step_bb, node.anchor);
            cur_pc = ctx.bb_last[&step_bb];
            if let Some(prev) = old_last {
                ctx.bb_last.insert(step_bb, prev);
            } else {
                ctx.bb_last.remove(&step_bb);
            }
        }

        match &node.term {
            InlineTerm::Goto(dst) => {
                if let Some(dst_p) = ctx.bb_start_of(synth_id(*dst)) {
                    let t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_ingraph{sub_bb_seq}_goto"),
                        Some(ctx.unit),
                        SemanticAction::NoopControl,
                        node.anchor,
                    );
                    ctx.net.add_input(cur_pc, t, 1);
                    ctx.net.add_output(t, dst_p, 1);
                }
            }
            InlineTerm::Switch(targets) => {
                for (arm_i, &dst) in targets.iter().enumerate() {
                    if let Some(dst_p) = ctx.bb_start_of(synth_id(dst)) {
                        let t = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_ingraph{sub_bb_seq}_sw{arm_i}"),
                            Some(ctx.unit),
                            SemanticAction::NoopControl,
                            node.anchor,
                        );
                        ctx.net.add_input(cur_pc, t, 1);
                        ctx.net.add_output(t, dst_p, 1);
                    }
                }
            }
            InlineTerm::LockAcquire {
                kind,
                guard_key,
                receiver_key,
                target: dst,
                anchor,
            } => {
                let step_target = Some(synth_id(*dst));
                let term = CirTerminator::LockAcquire {
                    kind: *kind,
                    guard_key: *guard_key,
                    receiver_key: *receiver_key,
                    target: step_target,
                    unwind: None,
                    anchor: *anchor,
                };
                let model = sync_locks::SyncLockModel;
                if !model.lower_term(ctx, step_bb, cur_pc, &term) {
                    let t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_ingraph{sub_bb_seq}_noop"),
                        Some(ctx.unit),
                        SemanticAction::NoopControl,
                        *anchor,
                    );
                    ctx.net.add_input(cur_pc, t, 1);
                    ctx.connect_to_target(t, step_target);
                }
            }
            InlineTerm::LockRelease {
                kind,
                guard_key,
                target: dst,
                anchor,
            } => {
                let step_target = Some(synth_id(*dst));
                let term = CirTerminator::LockRelease {
                    guard_key: *guard_key,
                    kind: *kind,
                    target: step_target,
                    is_cleanup: false,
                    anchor: *anchor,
                };
                let model = sync_locks::SyncLockModel;
                if !model.lower_term(ctx, step_bb, cur_pc, &term) {
                    let t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_ingraph{sub_bb_seq}_noop"),
                        Some(ctx.unit),
                        SemanticAction::NoopControl,
                        *anchor,
                    );
                    ctx.net.add_input(cur_pc, t, 1);
                    ctx.connect_to_target(t, step_target);
                }
            }
            InlineTerm::AtomicAccess {
                atomic_key,
                op,
                ord,
                target: dst,
                anchor,
            } => {
                let step_target = Some(synth_id(*dst));
                let term = CirTerminator::AtomicAccess {
                    atomic_key: *atomic_key,
                    op: *op,
                    ord: *ord,
                    target: step_target,
                    anchor: *anchor,
                };
                let model = atomics::AtomicModel;
                if !model.lower_term(ctx, step_bb, cur_pc, &term) {
                    let t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_ingraph{sub_bb_seq}_noop"),
                        Some(ctx.unit),
                        SemanticAction::NoopControl,
                        *anchor,
                    );
                    ctx.net.add_input(cur_pc, t, 1);
                    ctx.connect_to_target(t, step_target);
                }
            }
            InlineTerm::Return => {
                let t = ctx.net.add_transition(
                    format!("{fn_name}_bb{bb}_ingraph{sub_bb_seq}_ret"),
                    Some(ctx.unit),
                    SemanticAction::NoopControl,
                    call_anchor,
                );
                ctx.net.add_input(cur_pc, t, 1);
                ctx.connect_to_target(t, target);
            }
            InlineTerm::Unreachable => {}
        }
    }

    for sid in inserted_sids {
        ctx.bb_start.remove(&sid);
    }
}

fn attach_uncommitted_effects_for_unit(
    net: &mut NetBuilder,
    db: &DiagnosticDb,
    unit: ExecUnitId,
    fn_name: &str,
) {
    let mut effect_trans: Vec<(TransId, SourceAnchorId)> = Vec::new();
    let mut barrier_arrive_trans: Vec<(TransId, SourceAnchorId)> = Vec::new();
    let mut return_trans: Vec<TransId> = Vec::new();
    let mut suspend_trans: FxHashSet<TransId> = FxHashSet::default();
    let mut place_to_unit_trans: FxHashMap<PlaceId, Vec<TransId>> = FxHashMap::default();
    let mut trans_out_places: FxHashMap<TransId, Vec<PlaceId>> = FxHashMap::default();

    let mut unit_ret_trans: FxHashSet<TransId> = FxHashSet::default();
    for t in net.transitions() {
        if t.unit != Some(unit) {
            continue;
        }
        match &t.action {
            SemanticAction::SuspendAwait { .. }
            | SemanticAction::TimerWait { .. }
            | SemanticAction::WaitPark { .. } => {
                suspend_trans.insert(t.id);
            }
            SemanticAction::BarrierArrive { .. } => {
                suspend_trans.insert(t.id);
                barrier_arrive_trans.push((t.id, t.anchor));
            }
            SemanticAction::AcquireTry { res, .. } => {
                if db.resource(*res).is_some_and(|r| {
                    matches!(
                        r.kind,
                        pn_ir::ResourceKind::AsyncMutex
                            | pn_ir::ResourceKind::AsyncRwLock { .. }
                            | pn_ir::ResourceKind::Semaphore { .. }
                            | pn_ir::ResourceKind::ChannelBounded { .. }
                    )
                }) {
                    suspend_trans.insert(t.id);
                }
            }
            SemanticAction::AtomicStore { .. }
            | SemanticAction::AtomicRmw { .. }
            | SemanticAction::ChannelSend { .. }
            | SemanticAction::ChannelRecv { .. } => {
                effect_trans.push((t.id, t.anchor));
            }
            SemanticAction::SharedMem(evs) if evs.iter().any(|e| e.is_write) => {
                effect_trans.push((t.id, t.anchor));
            }
            SemanticAction::FuncReturn { .. } => {
                return_trans.push(t.id);
                unit_ret_trans.insert(t.id);
            }
            _ => {}
        }
    }

    if (suspend_trans.is_empty() || effect_trans.is_empty()) && barrier_arrive_trans.is_empty() {
        return;
    }

    let unit_trans: FxHashSet<TransId> = net
        .transitions()
        .iter()
        .filter(|t| t.unit == Some(unit) && !unit_ret_trans.contains(&t.id))
        .map(|t| t.id)
        .collect();
    for arc in net.arcs() {
        if !unit_trans.contains(&arc.trans) {
            continue;
        }
        match arc.kind {
            NetArcKind::Input(_) => {
                place_to_unit_trans.entry(arc.place).or_default().push(arc.trans);
            }
            NetArcKind::Output(_) => {
                if let Some(pm) = net.places().get(arc.place.index())
                    && matches!(
                        pm.role,
                        PlaceRoleKind::Control(u)
                            | PlaceRoleKind::ContendWait { unit: u, .. }
                            | PlaceRoleKind::ParkWait { unit: u, .. }
                            if u == unit
                    )
                {
                    trans_out_places.entry(arc.trans).or_default().push(arc.place);
                }
            }
            _ => {}
        }
    }

    // Attach `UncommittedEffect` only when a suspend point is actually reachable
    // strictly after the side-effect transition (so mutations after the final `.await`
    // remain cancel-safe).
    for (tid, anchor) in effect_trans {
        let mut visited_places: FxHashSet<PlaceId> = FxHashSet::default();
        let mut visited_trans: FxHashSet<TransId> = FxHashSet::default();
        let mut q: VecDeque<PlaceId> = VecDeque::new();
        if let Some(outs) = trans_out_places.get(&tid) {
            for &p in outs {
                if visited_places.insert(p) {
                    q.push_back(p);
                }
            }
        }
        let mut reaches_suspend = false;
        'bfs: while let Some(p) = q.pop_front() {
            if let Some(ts) = place_to_unit_trans.get(&p) {
                for &next_t in ts {
                    if suspend_trans.contains(&next_t) {
                        reaches_suspend = true;
                        break 'bfs;
                    }
                    if visited_trans.insert(next_t)
                        && let Some(outs) = trans_out_places.get(&next_t)
                    {
                        for &np in outs {
                            if visited_places.insert(np) {
                                q.push_back(np);
                            }
                        }
                    }
                }
            }
        }
        if !reaches_suspend {
            continue;
        }
        let eff_p = net.add_place(
            format!("{fn_name}_eff_t{}", tid.0),
            PlaceRoleKind::UncommittedEffect {
                unit,
                site: tid.0,
                kind: pn_ir::UncommittedEffectKind::HeuristicSideEffect,
            },
            0,
            Some(1),
            anchor,
        );
        net.add_output(tid, eff_p, 1);
        for &rt in &return_trans {
            net.add_arc(eff_p, rt, NetArcKind::Reset);
        }
    }

    // `Barrier::wait()` inside a cancellable `select!` coroutine mutates arrival state
    // while parked at `ParkWait` (`BarrierArrive` -> `WaitWake`) and is not cancel-safe
    // (`tokio#6493`). Clear the effect once `WaitWake` completes or on normal return.
    for (arr_t, anchor) in barrier_arrive_trans {
        let eff_p = net.add_place(
            format!("{fn_name}_barrier_eff_t{}", arr_t.0),
            PlaceRoleKind::UncommittedEffect {
                unit,
                site: arr_t.0,
                kind: pn_ir::UncommittedEffectKind::ModeledProtocol,
            },
            0,
            Some(1),
            anchor,
        );
        net.add_output(arr_t, eff_p, 1);
        if let Some(outs) = trans_out_places.get(&arr_t) {
            for &p in outs {
                if let Some(next_ts) = place_to_unit_trans.get(&p) {
                    for &nt in next_ts {
                        if matches!(
                            net.transitions().get(nt.index()).map(|t| &t.action),
                            Some(SemanticAction::WaitWake { .. })
                        ) {
                            net.add_input(eff_p, nt, 1);
                        }
                    }
                }
            }
        }
        for &rt in &return_trans {
            net.add_arc(eff_p, rt, NetArcKind::Reset);
        }
    }
}

fn register_multi_guard_held_entry(
    prog: &CirProgram,
    net: &mut NetBuilder,
    res: &mut ResourceTable,
    caller_func_id: u32,
    unit: ExecUnitId,
    kind: pn_ir::LockKind,
    guard_key: AliasKey,
    receiver_key: AliasKey,
    anchor: SourceAnchorId,
) {
    if res.lock_guard_to_resource.contains_key(&guard_key) {
        return;
    }
    let mut seen_res = FxHashSet::default();
    let mut cands = Vec::new();
    for m in res
        .lock_receiver_lookup
        .find_matches(&receiver_key, &prog.pts)
    {
        if m.2.is_async() == kind.is_async()
            && m.2.is_rwlock() == kind.is_rwlock()
            && seen_res.insert(m.0)
        {
            cands.push(m);
            if cands.len() >= 8 {
                break;
            }
        }
    }
    if !cands.is_empty() {
        let entry = res
            .multi_guard_held
            .entry((caller_func_id, guard_key))
            .or_default();
        for (res_id, pool_place, resolved_kind) in cands {
            if entry.iter().any(|e| e.0 == res_id) {
                continue;
            }
            let eff = if resolved_kind.is_rwlock() {
                kind
            } else {
                resolved_kind
            };
            let place_name = if guard_key.func_id == caller_func_id {
                format!(
                    "multi_held_u{}_r{}_l{}_{}",
                    unit.index(),
                    res_id.index(),
                    guard_key.local,
                    guard_key.slot_tag()
                )
            } else {
                format!(
                    "multi_held_u{}_r{}_f{}_l{}_{}",
                    unit.index(),
                    res_id.index(),
                    guard_key.func_id,
                    guard_key.local,
                    guard_key.slot_tag()
                )
            };
            let held_p = net.add_place(
                place_name,
                PlaceRoleKind::HeldGuard { unit, res: res_id },
                0,
                Some(1),
                anchor,
            );
            entry.push((res_id, pool_place, held_p, eff));
        }
    }
}

fn prepare_multi_target_held_places(
    prog: &CirProgram,
    net: &mut NetBuilder,
    res: &mut ResourceTable,
    _opts: &LowerOptions,
) {
    for func in &prog.funcs {
        let Some(&(_, _, unit)) = res.func_places.get(&func.id) else {
            continue;
        };
        for block in &func.blocks {
            match &block.term {
                CirTerminator::LockAcquire {
                    kind,
                    guard_key,
                    receiver_key,
                    anchor,
                    ..
                } => {
                    register_multi_guard_held_entry(
                        prog,
                        net,
                        res,
                        func.id,
                        unit,
                        *kind,
                        *guard_key,
                        *receiver_key,
                        *anchor,
                    );
                }
                CirTerminator::Call { callee_funcs, .. } if callee_funcs.len() == 1 => {
                    // Summarized `InlineLeaf`/`InlineGraph` helpers are lowered directly
                    // into the caller's `func.id` and `unit`, so any bridge-key lock they
                    // acquire must also have its `multi_guard_held` tracker pre-allocated
                    // under `(caller.id, guard_key)` to avoid falling back to `_inline_noop`
                    // on `LockRelease` and leaking the lock.
                    let inlined_acquires: Vec<(pn_ir::LockKind, AliasKey, AliasKey, SourceAnchorId)> =
                        match res.func_summaries.get(&callee_funcs[0]) {
                            Some(FuncSummary::InlineLeaf { steps }) => steps
                                .iter()
                                .filter_map(|step| match step {
                                    SummaryStep::LockAcquire {
                                        kind,
                                        guard_key,
                                        receiver_key,
                                        anchor,
                                    } => Some((*kind, *guard_key, *receiver_key, *anchor)),
                                    _ => None,
                                })
                                .collect(),
                            Some(FuncSummary::InlineGraph { nodes, .. }) => nodes
                                .iter()
                                .filter_map(|node| match &node.term {
                                    InlineTerm::LockAcquire {
                                        kind,
                                        guard_key,
                                        receiver_key,
                                        anchor,
                                        ..
                                    } => Some((*kind, *guard_key, *receiver_key, *anchor)),
                                    _ => None,
                                })
                                .collect(),
                            _ => Vec::new(),
                        };
                    for (kind, guard_key, receiver_key, anchor) in inlined_acquires {
                        register_multi_guard_held_entry(
                            prog,
                            net,
                            res,
                            func.id,
                            unit,
                            kind,
                            guard_key,
                            receiver_key,
                            anchor,
                        );
                    }
                }
                CirTerminator::SemaphoreAcquire {
                    sem_key,
                    permit_key,
                    permits,
                    anchor,
                    ..
                } if !res.semaphore_permit_to_resource.contains_key(permit_key) => {
                    let mut seen_res = FxHashSet::default();
                    let mut cands = Vec::new();
                    for m in res.semaphore_lookup.find_matches(sem_key, &prog.pts) {
                        if seen_res.insert(m.0) {
                            cands.push(m);
                            if cands.len() >= 8 {
                                break;
                            }
                        }
                    }
                    if !cands.is_empty() {
                        let entry = res
                            .multi_permit_held
                            .entry((func.id, *permit_key))
                            .or_default();
                        for (res_id, pool_place) in cands {
                            if entry.iter().any(|e| e.0 == res_id) {
                                continue;
                            }
                            let held_p = net.add_place(
                                format!(
                                    "multi_sem_held_u{}_r{}_l{}",
                                    unit.index(),
                                    res_id.index(),
                                    permit_key.local
                                ),
                                PlaceRoleKind::HeldGuard { unit, res: res_id },
                                0,
                                Some(1),
                                *anchor,
                            );
                            entry.push((res_id, pool_place, held_p, (*permits).max(1)));
                        }
                    }
                }
                _ => {}
            }
        }
    }
}
