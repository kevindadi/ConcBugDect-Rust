extern crate rustc_data_structures;
extern crate rustc_span;

use rustc_middle::ty::{TyKind, TypingEnv};

use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_middle::mir::{Body, Local, Operand, Rvalue, StatementKind, TerminatorKind};
use rustc_middle::ty::{self, Instance, TyCtxt};
use rustc_span::Span;

use crate::memory::ownership;
use crate::memory::pointsto::AliasId;
use crate::frontend::callgraph::InstanceId;
use crate::frontend::coroutine_layout::CoroutineLayoutResolver;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LockGuardId {
    pub instance_id: InstanceId,
    pub local: Local,
    /// Field index when the guard is stored inside a coroutine/struct state
    /// projection (e.g. `(*_state as variant#N).k`). `None` for a plain local.
    pub field: Option<u32>,
}

impl LockGuardId {
    pub fn new(instance_id: InstanceId, local: Local) -> Self {
        Self {
            instance_id,
            local,
            field: None,
        }
    }

    pub fn with_field(instance_id: InstanceId, local: Local, field: Option<u32>) -> Self {
        Self {
            instance_id,
            local,
            field,
        }
    }

    pub fn get_alias_id(&self) -> AliasId {
        AliasId {
            instance_id: self.instance_id,
            local: self.local,
            array_index: None,
            field: self.field,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CondVarId {
    pub instance_id: InstanceId,
    pub local: Local,
}

impl CondVarId {
    pub fn new(instance_id: InstanceId, local: Local) -> Self {
        Self { instance_id, local }
    }

    pub fn get_alias_id(&self) -> AliasId {
        AliasId::new(self.instance_id, self.local)
    }
}

pub type CondvarMap<'tcx> = FxHashMap<CondVarId, String>;

#[derive(Clone, Debug)]
pub enum LockGuardTy<'tcx> {
    StdMutex(ty::Ty<'tcx>),
    ParkingLotMutex(ty::Ty<'tcx>),
    SpinMutex(ty::Ty<'tcx>),
    StdRwLockRead(ty::Ty<'tcx>),
    StdRwLockWrite(ty::Ty<'tcx>),
    ParkingLotRead(ty::Ty<'tcx>),
    ParkingLotWrite(ty::Ty<'tcx>),
    SpinRead(ty::Ty<'tcx>),
    SpinWrite(ty::Ty<'tcx>),
}

use crate::util::has_pn_attribute;

impl<'tcx> LockGuardTy<'tcx> {
    pub fn from_local_ty(local_ty: ty::Ty<'tcx>, tcx: TyCtxt<'tcx>) -> Option<Self> {
        if let ty::TyKind::Adt(adt_def, substs) = local_ty.kind() {
            let def_id = adt_def.did();
            // Check for attributes first
            if has_pn_attribute(tcx, def_id, "pn_mutex_guard") {
                if let Some(inner) = substs.types().next() {
                    return Some(LockGuardTy::StdMutex(inner));
                }
            }
            if has_pn_attribute(tcx, def_id, "pn_rwlock_read_guard") {
                if let Some(inner) = substs.types().next() {
                    return Some(LockGuardTy::StdRwLockRead(inner));
                }
            }
            if has_pn_attribute(tcx, def_id, "pn_rwlock_write_guard") {
                if let Some(inner) = substs.types().next() {
                    return Some(LockGuardTy::StdRwLockWrite(inner));
                }
            }

            let path = tcx.def_path_str(def_id);

            if !path.contains("MutexGuard")
                && !path.contains("RwLockReadGuard")
                && !path.contains("RwLockWriteGuard")
            {
                return None;
            }
            let first_part = path.split('<').next()?;
            if first_part.contains("MutexGuard") {
                if first_part.contains("async")
                    || first_part.contains("tokio")
                    || first_part.contains("future")
                    || first_part.contains("loom")
                {
                    None
                } else if first_part.contains("spin") {
                    Some(LockGuardTy::SpinMutex(substs.types().next()?))
                } else if first_part.contains("lock_api") || first_part.contains("parking_lot") {
                    Some(LockGuardTy::ParkingLotMutex(substs.types().nth(1)?))
                } else {
                    Some(LockGuardTy::StdMutex(substs.types().next()?))
                }
            } else if first_part.contains("RwLockReadGuard") {
                if first_part.contains("async")
                    || first_part.contains("tokio")
                    || first_part.contains("future")
                    || first_part.contains("loom")
                {
                    None
                } else if first_part.contains("spin") {
                    Some(LockGuardTy::SpinRead(substs.types().next()?))
                } else if first_part.contains("lock_api") || first_part.contains("parking_lot") {
                    Some(LockGuardTy::ParkingLotRead(substs.types().nth(1)?))
                } else {
                    Some(LockGuardTy::StdRwLockRead(substs.types().next()?))
                }
            } else if first_part.contains("RwLockWriteGuard") {
                if first_part.contains("async")
                    || first_part.contains("tokio")
                    || first_part.contains("future")
                    || first_part.contains("loom")
                {
                    None
                } else if first_part.contains("spin") {
                    Some(LockGuardTy::SpinWrite(substs.types().next()?))
                } else if first_part.contains("lock_api") || first_part.contains("parking_lot") {
                    Some(LockGuardTy::ParkingLotWrite(substs.types().nth(1)?))
                } else {
                    Some(LockGuardTy::StdRwLockWrite(substs.types().next()?))
                }
            } else {
                None
            }
        } else {
            None
        }
    }
}

#[derive(Clone, Debug)]
pub struct LockGuardInfo<'tcx> {
    pub lockguard_ty: LockGuardTy<'tcx>,
    pub span: Span,
}

impl<'tcx> LockGuardInfo<'tcx> {
    pub fn new(lockguard_ty: LockGuardTy<'tcx>, span: Span) -> Self {
        Self { lockguard_ty, span }
    }
}

pub type LockGuardMap<'tcx> = FxHashMap<LockGuardId, LockGuardInfo<'tcx>>;

/// How a local obtained its value, used to trace a lock guard back to the
/// receiver of its acquiring `lock()/read()/write()` call.
#[derive(Clone, Debug)]
enum DefSource<'tcx> {
    /// `dest = lock(receiver, ..)` 鈥?records the receiver place (local + optional field).
    LockAcquire { local: Local, field: Option<u32> },
    /// `dest = move/copy src` 鈥?stores the full source place (local + projection).
    Forward {
        local: Local,
        projection: Vec<
            rustc_middle::mir::ProjectionElem<rustc_middle::mir::Local, rustc_middle::ty::Ty<'tcx>>,
        >,
    },
    /// `dest = &borrow(place)` 鈥?records the base local and field of the borrowed place.
    /// Used to recover field info from expressions like `_4 = &((*_1).0: Mutex<bool>)`.
    Borrow { base: Local, field: Option<u32> },
}

impl<'tcx> PartialEq for DefSource<'tcx> {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (DefSource::Forward { local: la, .. }, DefSource::Forward { local: lb, .. }) => {
                la == lb
            }
            (
                DefSource::LockAcquire {
                    local: la,
                    field: fa,
                },
                DefSource::LockAcquire {
                    local: lb,
                    field: fb,
                },
            ) => la == lb && fa == fb,
            (
                DefSource::Borrow {
                    base: ba,
                    field: fa,
                },
                DefSource::Borrow {
                    base: bb,
                    field: fb,
                },
            ) => ba == bb && fa == fb,
            _ => false,
        }
    }
}

impl<'tcx> Eq for DefSource<'tcx> {}

impl<'tcx> std::hash::Hash for DefSource<'tcx> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        match self {
            DefSource::Forward { local, .. } => {
                0u8.hash(state);
                local.hash(state);
            }
            DefSource::LockAcquire { local, field } => {
                1u8.hash(state);
                local.hash(state);
                field.hash(state);
            }
            DefSource::Borrow { base, field } => {
                2u8.hash(state);
                base.hash(state);
                field.hash(state);
            }
        }
    }
}

pub struct BlockingCollector<'a, 'b, 'tcx> {
    instance_id: InstanceId,
    instance: &'a Instance<'tcx>,
    body: &'b Body<'tcx>,
    tcx: TyCtxt<'tcx>,
    coro_layout: Option<CoroutineLayoutResolver<'tcx>>,
    pub lockguards: LockGuardMap<'tcx>,
    pub condvars: CondvarMap<'tcx>,
    /// Maps each lock guard to the alias id of the lock object it guards (the
    /// receiver of the acquiring call). Used to group guards by the *lock they
    /// protect* rather than by guard-pointer aliasing.
    pub lock_objects: FxHashMap<LockGuardId, AliasId>,
}

impl<'a, 'b, 'tcx> BlockingCollector<'a, 'b, 'tcx> {
    pub fn new(
        instance_id: InstanceId,
        instance: &'a Instance<'tcx>,
        body: &'b Body<'tcx>,
        tcx: TyCtxt<'tcx>,
    ) -> Self {
        let coro_layout = CoroutineLayoutResolver::new(tcx, *instance, body);
        Self {
            instance_id,
            instance,
            body,
            tcx,
            coro_layout,
            lockguards: Default::default(),
            condvars: Default::default(),
            lock_objects: Default::default(),
        }
    }

    pub fn analyze(&mut self) {
        for (local, local_decl) in self.body.local_decls.iter_enumerated() {
            let typing_env =
                TypingEnv::post_analysis_no_rigid_aliases(self.tcx, self.instance.def_id());
            let local_ty = crate::util::safe_instantiate_mir_ty(
                self.tcx,
                *self.instance,
                typing_env,
                local_decl.ty,
            );
            if let Some(lockguard_ty) = LockGuardTy::from_local_ty(local_ty, self.tcx) {
                let lockguard_id = LockGuardId::new(self.instance_id, local);
                let lockguard_info = LockGuardInfo::new(lockguard_ty, local_decl.source_info.span);
                self.lockguards.insert(lockguard_id, lockguard_info);
            }

            let mut peeled_ty = local_ty;
            while let TyKind::Ref(_, inner, _) = peeled_ty.kind() {
                peeled_ty = *inner;
            }
            if let TyKind::Adt(adt_def, _) = peeled_ty.kind() {
                let def_id = adt_def.did();
                if has_pn_attribute(self.tcx, def_id, "pn_condvar") {
                    log::debug!(
                        "[condvar-detect] attr match: instance={:?} local={:?} ty={} path={} span={:?}",
                        self.instance.def_id(),
                        local,
                        local_ty,
                        self.tcx.def_path_str(def_id),
                        local_decl.source_info.span,
                    );
                    self.condvars.insert(
                        CondVarId::new(self.instance_id, local),
                        format!("{:?}", local_decl.source_info.span),
                    );
                } else {
                    let path = self.tcx.def_path_str(def_id);
                    if path.starts_with("std::sync::Condvar")
                        || path.starts_with("parking_lot::Condvar")
                        || path.starts_with("parking_lot::condvar::Condvar")
                    {
                        log::debug!(
                            "[condvar-detect] std/parking_lot match: instance={:?} local={:?} ty={} path={} span={:?}",
                            self.instance.def_id(),
                            local,
                            local_ty,
                            path,
                            local_decl.source_info.span,
                        );
                        self.condvars.insert(
                            CondVarId::new(self.instance_id, local),
                            format!("{:?}", local_decl.source_info.span),
                        );
                    }
                }
            }
        }

        self.resolve_lock_objects();
    }

    /// For every collected guard, walk backward through moves, smart-pointer
    /// derefs, and `Result`/`Option` extractors to the acquiring `lock()` call
    /// and record the receiver (the lock object). Guards whose receiver cannot be
    /// determined are simply left out 鈥?the consumer falls back to guard
    /// aliasing for those, preserving the previous (sound) behavior.
    fn resolve_lock_objects(&mut self) {
        // A guard local can be defined in several places: a loop-carried guard
        // is assigned by the original `lock().unwrap()` *and* re-assigned from
        // `Condvar::wait(...)` every iteration. A single-def map would lose the
        // original acquire (the loop back-edge overwrites it), so we keep all
        // definitions and resolve the first chain that reaches a receiver.
        let mut def_source: FxHashMap<Local, Vec<DefSource<'tcx>>> = FxHashMap::default();

        // Defer projected wrapper/condvar-wait destinations (e.g. coroutine-state
        // fields assigned by `Mutex::lock().unwrap()`) until `def_source` has been
        // collected across all basic blocks, because MIR block order may place the
        // `unwrap()` block before the defining `lock()` block.
        let mut pending_projected: Vec<(
            rustc_middle::mir::Place<'tcx>,
            Local,
            Vec<rustc_middle::mir::ProjectionElem<Local, rustc_middle::ty::Ty<'tcx>>>,
            Span,
        )> = Vec::new();
        // Defer lock-acquire receiver tracing until after every basic block has
        // contributed to `def_source`, so multi-branch receivers (`if c { &a }
        // else { &b }`) see all defining branches regardless of block order.
        let mut pending_lock_acquires: Vec<(
            rustc_middle::mir::Place<'tcx>,
            Local,
            Option<u32>,
            Span,
        )> = Vec::new();

        for bb in self.body.basic_blocks.iter() {
            for stmt in &bb.statements {
                if let StatementKind::Assign(boxed) = &stmt.kind {
                    let (place, rvalue) = &**boxed;
                    if !place.projection.is_empty() {
                        if let Rvalue::Use(Operand::Move(src) | Operand::Copy(src), _) = rvalue {
                            pending_projected.push((
                                *place,
                                src.local,
                                src.projection.to_vec(),
                                stmt.source_info.span,
                            ));
                        }
                        continue;
                    }
                    if let Rvalue::Use(Operand::Move(src) | Operand::Copy(src), _) = rvalue {
                        // Store the full source place including projection
                        let proj = src.projection.to_vec();
                        def_source
                            .entry(place.local)
                            .or_default()
                            .push(DefSource::Forward {
                                local: src.local,
                                projection: proj,
                            });
                    } else if let Rvalue::Ref(_, _, borrow) = rvalue {
                        // Handle `_4 = &((*_1).0: Mutex<bool>)` and coroutine field borrows.
                        // Keep raw MIR field index here because PTA indexes `LocArena` by raw MIR `Field(f)`.
                        let base = borrow.local;
                        let field = borrow.projection.iter().rev().find_map(|elem| {
                            if let rustc_middle::mir::ProjectionElem::Field(f, _) = elem {
                                Some(f.as_u32())
                            } else {
                                None
                            }
                        });
                        def_source
                            .entry(place.local)
                            .or_default()
                            .push(DefSource::Borrow { base, field });
                    }
                }
            }

            let term = &bb.terminator;
            if let TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } = &term.kind
            {
                let Some((def_id, substs)) = func.const_fn_def() else {
                    continue;
                };
                let arg0_place = args.first().and_then(|a| a.node.place());
                if let Some(arg_place) = arg0_place {
                    let local = arg_place.local;
                    let projection = arg_place.projection.to_vec();
                    // Check if this is a lock acquire call
                    if ownership::is_lock_acquire(def_id, self.tcx) {
                        let arg_field = projection.iter().rev().find_map(|elem| {
                            if let rustc_middle::mir::ProjectionElem::Field(f, _) = elem {
                                Some(f.as_u32())
                            } else {
                                None
                            }
                        });
                        pending_lock_acquires.push((
                            *destination,
                            local,
                            arg_field,
                            term.source_info.span,
                        ));
                    } else if ownership::is_wrapper_extract(def_id, self.tcx)
                        || ownership::is_arc_rc_deref(def_id, substs, self.tcx)
                        || ownership::is_arc_or_rc_clone(def_id, substs, self.tcx)
                        || (destination.projection.is_empty()
                            && self.lockguards.contains_key(&LockGuardId::new(
                                self.instance_id,
                                destination.local,
                            )))
                    {
                        if destination.projection.is_empty() {
                            // `Result::unwrap()`, `Arc/Rc::deref()`, `Arc/Rc::clone()`, and any other
                            // guard-producing call (e.g. custom `HandyRwLock::rl/wl`
                            // wrappers) do not change which lock object a guard
                            // protects; they only re-express the receiver through a
                            // temporary local, so forward arg0.
                            def_source.entry(destination.local).or_default().push(
                                DefSource::Forward {
                                    local,
                                    projection: projection.to_vec(),
                                },
                            );
                        } else {
                            pending_projected.push((
                                *destination,
                                local,
                                projection.to_vec(),
                                term.source_info.span,
                            ));
                        }
                    } else if ownership::is_condvar_wait(def_id, self.tcx) {
                        // `Condvar::wait(&self, guard)` releases the lock on
                        // entry and re-acquires it on return, so the returned
                        // guard protects the *same* mutex as the passed-in
                        // guard. Forward the guard argument (arg1); arg0 is
                        // the condvar itself.
                        if let Some((g_local, g_proj)) = args.get(1).and_then(|a| match &a.node {
                            rustc_middle::mir::Operand::Move(p)
                            | rustc_middle::mir::Operand::Copy(p) => {
                                Some((p.local, p.projection.to_vec()))
                            }
                            _ => None,
                        }) {
                            if destination.projection.is_empty() {
                                def_source.entry(destination.local).or_default().push(
                                    DefSource::Forward {
                                        local: g_local,
                                        projection: g_proj,
                                    },
                                );
                            } else {
                                pending_projected.push((
                                    *destination,
                                    g_local,
                                    g_proj,
                                    term.source_info.span,
                                ));
                            }
                        }
                    }
                }
            }
        }

        // Resolve deferred lock-acquire receivers now that `def_source` covers
        // every basic block in the body.
        for (destination, arg_local, arg_field, span) in pending_lock_acquires {
            let mut receiver_local = arg_local;
            let mut receiver_field = arg_field;
            if let Some((r_local, r_field)) = Self::trace_to_receiver(&def_source, receiver_local) {
                receiver_local = r_local;
                receiver_field = receiver_field.or(r_field);
            }
            if destination.projection.is_empty() {
                def_source.entry(destination.local).or_default().push(
                    DefSource::LockAcquire {
                        local: receiver_local,
                        field: receiver_field,
                    },
                );
            } else {
                self.register_projected_guard(
                    &destination,
                    receiver_local,
                    receiver_field,
                    span,
                );
            }
        }

        let guard_ids: Vec<LockGuardId> = self.lockguards.keys().copied().collect();
        for guard_id in guard_ids {
            // Projected guards (coroutine-state fields) already have their
            // receiver recorded directly at the lock-acquire site.
            if guard_id.field.is_some() {
                continue;
            }
            if let Some((local, field)) = Self::resolve_guard_receiver(
                &def_source,
                &self.lockguards,
                self.instance_id,
                guard_id.local,
                &mut FxHashSet::default(),
            ) {
                let alias_id = AliasId {
                    instance_id: self.instance_id,
                    local,
                    array_index: None,
                    field,
                };
                self.lock_objects.insert(guard_id, alias_id);
            }
        }

        // Resolve projected wrapper/condvar-wait guard destinations now that
        // `def_source` covers every basic block in the body.
        for (dest_place, src_local, src_proj, span) in pending_projected {
            let resolved_slot = self
                .coro_layout
                .as_ref()
                .and_then(|cl| cl.resolve_place(&dest_place));
            let dest_ty = match &resolved_slot {
                Some(crate::frontend::coroutine_layout::CoroutinePlaceSlot::SavedLocal {
                    ty,
                    ..
                }) => *ty,
                _ => crate::util::safe_instantiate_mir_ty(
                    self.tcx,
                    *self.instance,
                    TypingEnv::post_analysis_no_rigid_aliases(self.tcx, self.instance.def_id()),
                    dest_place.ty(self.body, self.tcx).ty,
                ),
            };
            let Some(lockguard_ty) = LockGuardTy::from_local_ty(dest_ty, self.tcx) else {
                continue;
            };
            if let Some((recv_local, recv_field)) = Self::resolve_guard_receiver(
                &def_source,
                &self.lockguards,
                self.instance_id,
                src_local,
                &mut FxHashSet::default(),
            ) {
                let final_field = recv_field.or_else(|| {
                    src_proj.iter().find_map(|elem| {
                        if let rustc_middle::mir::ProjectionElem::Field(f, _) = elem {
                            Some(f.as_u32())
                        } else {
                            None
                        }
                    })
                });
                self.register_projected_guard(&dest_place, recv_local, final_field, span);
            } else {
                let field = self
                    .coro_layout
                    .as_ref()
                    .and_then(|cl| cl.canonical_field(&dest_place))
                    .or_else(|| {
                        dest_place.projection.iter().rev().find_map(|elem| {
                            if let rustc_middle::mir::ProjectionElem::Field(f, _) = elem {
                                Some(f.as_u32())
                            } else {
                                None
                            }
                        })
                    });
                let guard_id = LockGuardId::with_field(self.instance_id, dest_place.local, field);
                self.lockguards
                    .insert(guard_id, LockGuardInfo::new(lockguard_ty, span));
            }
        }
    }

    /// Register a lock guard whose destination is a projection (a field of a
    /// coroutine/struct state such as `(*_state as variant#N).k`). The receiver
    /// (the lock object) has already been resolved by the caller, so record the
    /// guard 鈫?receiver mapping directly.
    fn register_projected_guard(
        &mut self,
        destination: &rustc_middle::mir::Place<'tcx>,
        receiver_local: Local,
        receiver_field: Option<u32>,
        span: Span,
    ) {
        let resolved_slot = self
            .coro_layout
            .as_ref()
            .and_then(|cl| cl.resolve_place(destination));
        let field = self
            .coro_layout
            .as_ref()
            .and_then(|cl| cl.canonical_field(destination))
            .or_else(|| {
                destination.projection.iter().rev().find_map(|elem| {
                    if let rustc_middle::mir::ProjectionElem::Field(f, _) = elem {
                        Some(f.as_u32())
                    } else {
                        None
                    }
                })
            });
        let dest_ty = match &resolved_slot {
            Some(crate::frontend::coroutine_layout::CoroutinePlaceSlot::SavedLocal { ty, .. }) => *ty,
            _ => crate::util::safe_instantiate_mir_ty(
                self.tcx,
                *self.instance,
                TypingEnv::post_analysis_no_rigid_aliases(self.tcx, self.instance.def_id()),
                destination.ty(self.body, self.tcx).ty,
            ),
        };
        let Some(lockguard_ty) = LockGuardTy::from_local_ty(dest_ty, self.tcx) else {
            return;
        };
        let guard_id = LockGuardId::with_field(self.instance_id, destination.local, field);
        self.lockguards
            .insert(guard_id, LockGuardInfo::new(lockguard_ty, span));
        self.lock_objects.insert(
            guard_id,
            AliasId {
                instance_id: self.instance_id,
                local: receiver_local,
                array_index: None,
                field: receiver_field,
            },
        );
        log::debug!(
            "[lock-acquire] projected guard local={:?} field={:?} -> receiver local={:?} field={:?}",
            destination.local,
            field,
            receiver_local,
            receiver_field
        );
    }

    /// Normalize a `lock()` receiver local back to its base lock object through
    /// `&((*obj).field)` borrows and local alias/clone chains. When a local has
    /// multiple distinct definitions (e.g. `if c { &self.a } else { &self.b }`),
    /// stop at that local so PTA provides the sound union of all branch targets.
    fn trace_to_receiver(
        def_source: &FxHashMap<Local, Vec<DefSource<'tcx>>>,
        start: Local,
    ) -> Option<(Local, Option<u32>)> {
        let mut current = start;
        let mut last_borrow: Option<(Local, Option<u32>)> = None;
        let mut visited: FxHashSet<Local> = FxHashSet::default();
        for _ in 0..def_source.len().saturating_add(1) {
            if !visited.insert(current) {
                return last_borrow;
            }
            let Some(defs) = def_source.get(&current) else {
                return last_borrow;
            };
            let mut unique: Vec<&DefSource<'tcx>> = Vec::new();
            for d in defs {
                if !unique.contains(&d) {
                    unique.push(d);
                }
            }
            if unique.is_empty() {
                return last_borrow;
            }
            if unique.len() > 1 {
                return Some((current, None));
            }
            match unique[0] {
                DefSource::LockAcquire { local, field } => return Some((*local, *field)),
                DefSource::Borrow { base, field } => {
                    if field.is_some() {
                        return Some((*base, *field));
                    }
                    last_borrow = Some((*base, None));
                    if def_source.contains_key(base) {
                        current = *base;
                    } else {
                        return last_borrow;
                    }
                }
                DefSource::Forward { local, projection } => {
                    if last_borrow.is_some() {
                        let proj_field = projection.iter().rev().find_map(|elem| {
                            if let rustc_middle::mir::ProjectionElem::Field(f, _) = elem {
                                Some(f.as_u32())
                            } else {
                                None
                            }
                        });
                        last_borrow = Some((*local, proj_field));
                    }
                    current = *local;
                }
            }
        }
        last_borrow
    }

    /// Resolve a guard local to its lock object by walking all its definition
    /// chains (moves, borrows, wrapper extracts, condvar-wait forwards), with
    /// cycle detection for loop-carried guards. The first chain that reaches a
    /// receiver wins; a chain that loops back on itself is skipped.
    fn resolve_guard_receiver(
        def_source: &FxHashMap<Local, Vec<DefSource<'tcx>>>,
        lockguards: &LockGuardMap<'tcx>,
        instance_id: InstanceId,
        local: Local,
        visiting: &mut FxHashSet<Local>,
    ) -> Option<(Local, Option<u32>)> {
        let defs = def_source.get(&local)?;
        for def in defs {
            match def {
                DefSource::LockAcquire { local, field } => return Some((*local, *field)),
                DefSource::Borrow { base, field } => {
                    // `&((*obj).field)` 鈫?the lock object is `obj.field`.
                    // `&guard` (a borrow of a guard itself, e.g. the arg of a
                    // re-locking wrapper) 鈫?the guard's own receiver.
                    if lockguards.contains_key(&LockGuardId::new(instance_id, *base)) {
                        if visiting.insert(*base) {
                            if let Some(r) = Self::resolve_guard_receiver(
                                def_source,
                                lockguards,
                                instance_id,
                                *base,
                                visiting,
                            ) {
                                return Some(r);
                            }
                            visiting.remove(base);
                        }
                    } else {
                        return Some((*base, *field));
                    }
                }
                DefSource::Forward {
                    local: src,
                    projection,
                } => {
                    if visiting.insert(*src) {
                        if let Some((l, f)) = Self::resolve_guard_receiver(
                            def_source,
                            lockguards,
                            instance_id,
                            *src,
                            visiting,
                        ) {
                            let field = f.or_else(|| {
                                projection.iter().find_map(|elem| {
                                    if let rustc_middle::mir::ProjectionElem::Field(f, _) = elem {
                                        Some(f.as_u32())
                                    } else {
                                        None
                                    }
                                })
                            });
                            return Some((l, field));
                        }
                        visiting.remove(src);
                    }
                }
            }
        }
        None
    }
}
