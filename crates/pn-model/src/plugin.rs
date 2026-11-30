use std::collections::VecDeque;

use pn_ir::{
    AliasKey, AtomicOrd, CirFunc, CirProgram, CirStmtOp, CirTerminator, CompiledNet, DiagnosticDb,
    ExecUnitId, ExecUnitKind, LockKind, NetBuilder, PlaceId, PlaceRoleKind, ResourceId,
    SemanticAction, SharedAccessEvent, SourceAnchorId, TransId,
};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::alias_unifier::InvertedAliasLookup;
use crate::{atomics, channels, condvar_sync, shared_mem, sync_locks, tasks, tokio_async};

pub const DEFAULT_RWLOCK_CAPACITY: u16 = 10;
pub const DEFAULT_CHANNEL_CAPACITY: u16 = 16;

#[derive(Debug, Clone)]
pub struct LowerOptions {
    pub rwlock_capacity: u16,
    pub default_channel_capacity: u16,
    pub model_unwind_cleanup: bool,
    pub conservative_unknown_alias: bool,
    pub emit_atomic_ordering_segments: bool,
    pub emit_shared_mem: bool,
}

impl Default for LowerOptions {
    fn default() -> Self {
        Self {
            rwlock_capacity: DEFAULT_RWLOCK_CAPACITY,
            default_channel_capacity: DEFAULT_CHANNEL_CAPACITY,
            model_unwind_cleanup: false,
            conservative_unknown_alias: true,
            emit_atomic_ordering_segments: true,
            emit_shared_mem: true,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChannelPlaces {
    pub resource: ResourceId,
    pub items_ready: PlaceId,
    pub slots_free: Option<PlaceId>,
    pub closed_flag: PlaceId,
}

#[derive(Default)]
pub struct ResourceTable {
    pub lock_guard_to_resource: FxHashMap<AliasKey, (ResourceId, PlaceId, LockKind)>,
    pub lock_receiver_lookup: InvertedAliasLookup<(ResourceId, PlaceId, LockKind)>,
    pub condvar_to_resource: FxHashMap<AliasKey, (ResourceId, PlaceId)>,
    pub condvar_lookup: InvertedAliasLookup<(ResourceId, PlaceId)>,
    pub notify_to_resource: FxHashMap<AliasKey, (ResourceId, PlaceId, PlaceId)>,
    pub notify_lookup: InvertedAliasLookup<(ResourceId, PlaceId, PlaceId)>,
    pub semaphore_to_resource: FxHashMap<AliasKey, (ResourceId, PlaceId)>,
    pub semaphore_lookup: InvertedAliasLookup<(ResourceId, PlaceId)>,
    pub semaphore_permit_to_resource: FxHashMap<AliasKey, (ResourceId, PlaceId, u16)>,
    pub channel_by_pair: FxHashMap<pn_ir::Spur, ChannelPlaces>,
    pub channel_lookup: InvertedAliasLookup<ChannelPlaces>,
    pub barrier_to_resource: FxHashMap<AliasKey, (ResourceId, PlaceId)>,
    pub barrier_lookup: InvertedAliasLookup<(ResourceId, PlaceId)>,
    pub once_to_resource: FxHashMap<AliasKey, (ResourceId, PlaceId, PlaceId)>,
    pub once_lookup: InvertedAliasLookup<(ResourceId, PlaceId, PlaceId)>,
    pub atomic_lookup: InvertedAliasLookup<(ResourceId, PlaceId, AtomicOrd)>,
    pub shared_mem_lookup: InvertedAliasLookup<ResourceId>,
    pub func_places: FxHashMap<u32, (PlaceId, PlaceId, ExecUnitId)>,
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
    pub return_trans: Option<TransId>,
    pub ordered_spawn_ends: VecDeque<PlaceId>,
    pub spawn_handle_end: FxHashMap<AliasKey, (PlaceId, Option<ExecUnitId>)>,
    pub vec_spawn_ends: FxHashMap<u32, VecDeque<(PlaceId, Option<ExecUnitId>)>>,
    pub seg_index: u16,
    pub seg_place: Option<PlaceId>,
    pub seqcst_place: Option<PlaceId>,
    pub pending_shared_ops: Vec<SharedAccessEvent>,
    pub excluded_bbs: FxHashSet<u32>,
}

impl<'a> LoweringCtx<'a> {
    pub fn bb_start_of(&self, bb: u32) -> Option<PlaceId> {
        self.bb_start.get(&bb).copied()
    }

    pub fn connect_to_target(&mut self, t: TransId, target: Option<u32>) {
        if let Some(target_bb) = target {
            if let Some(p) = self.bb_start_of(target_bb) {
                self.net.add_output(t, p, 1);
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

    // 1. Register ExecUnit + Function Start/End places.
    for func in &prog.funcs {
        let fn_name = db.resolve(func.def_path).to_string();
        let unit_kind = if func.is_entry {
            ExecUnitKind::MainThread
        } else if func.is_coroutine {
            ExecUnitKind::AsyncTask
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

    // 2. Let every PrimitiveModel collect & unify resources.
    for model in &registry.models {
        model.register_resources(prog, db, &mut net, &mut res, opts);
    }

    // Create global SeqCst synchronization place if atomics exist and ordering segments are enabled.
    let mut shared_seqcst_place = None;
    if opts.emit_atomic_ordering_segments && !prog.funcs.is_empty() {
        let has_atomic = prog.funcs.iter().any(|f| {
            f.blocks
                .iter()
                .any(|b| matches!(b.term, CirTerminator::AtomicAccess { .. }))
        });
        if has_atomic {
            shared_seqcst_place = Some(net.add_place(
                "SeqCst_Global".to_string(),
                PlaceRoleKind::SeqCstGlobal,
                1,
                Some(1),
                SourceAnchorId::NONE,
            ));
        }
    }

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
            return_trans: None,
            ordered_spawn_ends: VecDeque::new(),
            spawn_handle_end: FxHashMap::default(),
            vec_spawn_ends: FxHashMap::default(),
            seg_index: 0,
            seg_place: None,
            seqcst_place: shared_seqcst_place,
            pending_shared_ops: Vec::new(),
            excluded_bbs: FxHashSet::default(),
        };

        if opts.emit_atomic_ordering_segments {
            let uses_atomics = func.blocks.iter().any(|b| {
                matches!(b.term, CirTerminator::AtomicAccess { .. })
            });
            if uses_atomics {
                let sp = ctx.net.add_place(
                    format!("seg_u{}_0", unit.index()),
                    PlaceRoleKind::OrderingSeg { unit, seg: 0 },
                    1,
                    Some(1),
                    SourceAnchorId::NONE,
                );
                ctx.seg_place = Some(sp);
            }
        }

        for block in &func.blocks {
            if block.is_cleanup && !opts.model_unwind_cleanup {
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

        // Entry start -> bb0
        if let Some(bb0) = ctx.bb_start_of(0) {
            let start_t = ctx.net.add_transition(
                format!("{fn_name}_start_t"),
                Some(unit),
                SemanticAction::FuncStart { unit },
                func.blocks.first().map_or(SourceAnchorId::NONE, |b| b.anchor),
            );
            ctx.net.add_input(func_start, start_t, 1);
            ctx.net.add_output(start_t, bb0, 1);
        }

        for block in &func.blocks {
            if ctx.excluded_bbs.contains(&block.id) {
                continue;
            }

            for op in &block.ops {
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
    }

    net.build()
}

fn lower_default_terminator(
    ctx: &mut LoweringCtx<'_>,
    bb: u32,
    bb_last: PlaceId,
    func_end: PlaceId,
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
            } else if let Some(sink) = ctx.res.unwind_sink {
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
            let ret_t = match ctx.return_trans {
                Some(t) => t,
                None => {
                    let t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_return"),
                        Some(ctx.unit),
                        SemanticAction::FuncReturn { unit: ctx.unit },
                        *anchor,
                    );
                    ctx.net.add_output(t, func_end, 1);
                    ctx.return_trans = Some(t);
                    t
                }
            };
            ctx.net.add_input(bb_last, ret_t, 1);
        }
        CirTerminator::Call {
            callee_funcs,
            target,
            anchor,
            ..
        } => {
            if let Some(&callee_id) = callee_funcs.first() {
                if let Some(&(c_start, c_end, _)) = ctx.res.func_places.get(&callee_id) {
                    let (enter_t, _, ret_t) = ctx.add_wait_ret_subnet(
                        &format!("{fn_name}_bb{bb}_call"),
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
                    return;
                }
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
            } else if let Some(sink) = ctx.res.unwind_sink {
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
        CirTerminator::Panic { anchor } => {
            if let Some(sink) = ctx.res.unwind_sink {
                let t = ctx.net.add_transition(
                    format!("{fn_name}_bb{bb}_term"),
                    Some(ctx.unit),
                    SemanticAction::UnwindPanic { unit: ctx.unit },
                    *anchor,
                );
                ctx.net.add_input(bb_last, t, 1);
                ctx.net.add_output(t, sink, 1);
            }
        }
        CirTerminator::Terminal { .. } => {}
        other => {
            let target = match other {
                CirTerminator::LockAcquire { target, .. }
                | CirTerminator::LockRelease { target, .. }
                | CirTerminator::CondvarWait { target, .. }
                | CirTerminator::CondvarNotify { target, .. }
                | CirTerminator::TokioNotifyWait { target, .. }
                | CirTerminator::TokioNotifySignal { target, .. }
                | CirTerminator::SemaphoreAcquire { target, .. }
                | CirTerminator::SemaphoreRelease { target, .. }
                | CirTerminator::ChannelSend { target, .. }
                | CirTerminator::ChannelRecv { target, .. }
                | CirTerminator::ChannelClose { target, .. }
                | CirTerminator::BarrierWait { target, .. }
                | CirTerminator::OnceCall { target, .. }
                | CirTerminator::AtomicAccess { target, .. }
                | CirTerminator::Spawn { target, .. }
                | CirTerminator::Join { target, .. }
                | CirTerminator::RayonJoin { target, .. }
                | CirTerminator::AsyncCombinator { target, .. }
                | CirTerminator::AsyncTimeout { target, .. } => *target,
                _ => None,
            };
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
