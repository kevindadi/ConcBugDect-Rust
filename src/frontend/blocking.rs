extern crate rustc_data_structures;
extern crate rustc_span;

use rustc_middle::ty::{TyKind, TypingEnv};

use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_middle::mir::{Body, Local, Operand, Rvalue, StatementKind, TerminatorKind};
use rustc_middle::ty::{self, Instance, TyCtxt};
use rustc_span::Span;

use pn_ir::AliasPath;

use crate::frontend::callgraph::InstanceId;
use crate::frontend::coroutine_layout::CoroutineLayoutResolver;
use crate::frontend::crate_scope::CrateExpansionPolicy;
use crate::frontend::mir_utils::place_to_alias_path;
use crate::memory::ownership;
use crate::memory::pointsto::AliasId;
use crate::memory::pta::builder::{compute_const_usize_locals, compute_ssa_eligible_locals};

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
        AliasId::from(*self)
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
/// receiver operand of its acquiring `lock()/read()/write()` call.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum DefSource {
    /// `dest = lock(receiver, ..)` — records the acquiring call's receiver place
    /// directly so whole-program PTA (with SSA, multi-level fields, and constant
    /// array indices) resolves the lock object without syntactic collapsing.
    LockAcquire {
        local: Local,
        proj: AliasPath,
        site_bb: Option<u32>,
    },
    /// `dest = move/copy src` or wrapper extract (`Result::unwrap`, `Condvar::wait`,
    /// guard-mapping combinator) forwarding a guard local.
    Forward { local: Local },
    /// `dest = &guard` — only followed when `base` is itself a tracked `LockGuard`
    /// (e.g., passing `&guard` to a re-locking wrapper).
    Borrow { base: Local, proj: AliasPath },
}

pub struct BlockingCollector<'a, 'b, 'tcx> {
    instance_id: InstanceId,
    instance: &'a Instance<'tcx>,
    body: &'b Body<'tcx>,
    tcx: TyCtxt<'tcx>,
    expansion_policy: &'a CrateExpansionPolicy,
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
        expansion_policy: &'a CrateExpansionPolicy,
    ) -> Self {
        let coro_layout = CoroutineLayoutResolver::new(tcx, *instance, body);
        Self {
            instance_id,
            instance,
            body,
            tcx,
            expansion_policy,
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

    /// For every collected guard, walk backward through moves, `Result`/`Option`
    /// extractors, and `Condvar::wait` forwards to the acquiring `lock()` call
    /// and record its receiver operand (`arg0` place + optional SSA site bb)
    /// directly for PTA resolution. Guards whose acquiring call cannot be found
    /// are left out so the consumer falls back to guard aliasing.
    fn resolve_lock_objects(&mut self) {
        let typing_env =
            TypingEnv::post_analysis_no_rigid_aliases(self.tcx, self.instance.def_id());
        let ssa_eligible_locals =
            compute_ssa_eligible_locals(self.tcx, self.body, *self.instance, typing_env);
        let const_usize_locals = compute_const_usize_locals(self.tcx, self.body, typing_env);

        // Keep all definitions per local so loop-carried guards (defined by both
        // initial `lock().unwrap()` and `Condvar::wait(...)`) preserve the original
        // acquire chain.
        let mut def_source: FxHashMap<Local, Vec<DefSource>> = FxHashMap::default();

        // Defer projected guard destinations (e.g. coroutine-state fields assigned
        // by `Mutex::lock().unwrap()`) until `def_source` covers all basic blocks.
        let mut pending_projected: Vec<(rustc_middle::mir::Place<'tcx>, Local, Span)> = Vec::new();

        for (bb_idx, bb) in self.body.basic_blocks.iter_enumerated() {
            let bb_u32 = bb_idx.as_u32();
            for stmt in &bb.statements {
                if let StatementKind::Assign(boxed) = &stmt.kind {
                    let (place, rvalue) = &**boxed;
                    if !place.projection.is_empty() {
                        if let Rvalue::Use(Operand::Move(src) | Operand::Copy(src), _) = rvalue {
                            pending_projected.push((*place, src.local, stmt.source_info.span));
                        }
                        continue;
                    }
                    if let Rvalue::Use(Operand::Move(src) | Operand::Copy(src), _) = rvalue {
                        def_source
                            .entry(place.local)
                            .or_default()
                            .push(DefSource::Forward { local: src.local });
                    } else if let Rvalue::Ref(_, _, borrow) = rvalue {
                        let proj = place_to_alias_path(
                            self.tcx,
                            self.body,
                            *self.instance,
                            typing_env,
                            borrow,
                            &const_usize_locals,
                            self.expansion_policy,
                        );
                        def_source
                            .entry(place.local)
                            .or_default()
                            .push(DefSource::Borrow {
                                base: borrow.local,
                                proj,
                            });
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
                let Some((def_id, _substs)) = func.const_fn_def() else {
                    continue;
                };
                let arg0_place = args.first().and_then(|a| a.node.place());
                if let Some(arg_place) = arg0_place {
                    let local = arg_place.local;
                    let arg_proj = place_to_alias_path(
                        self.tcx,
                        self.body,
                        *self.instance,
                        typing_env,
                        &arg_place,
                        &const_usize_locals,
                        self.expansion_policy,
                    );
                    let site_bb = ssa_eligible_locals.contains(&local).then_some(bb_u32);

                    if ownership::is_lock_acquire(def_id, self.tcx) {
                        if destination.projection.is_empty() {
                            def_source.entry(destination.local).or_default().push(
                                DefSource::LockAcquire {
                                    local,
                                    proj: arg_proj,
                                    site_bb,
                                },
                            );
                        } else {
                            self.register_projected_guard(
                                destination,
                                local,
                                arg_proj,
                                site_bb,
                                term.source_info.span,
                            );
                        }
                    } else if ownership::is_wrapper_extract(def_id, self.tcx) {
                        if destination.projection.is_empty() {
                            def_source
                                .entry(destination.local)
                                .or_default()
                                .push(DefSource::Forward { local });
                        } else {
                            pending_projected.push((*destination, local, term.source_info.span));
                        }
                    } else if ownership::is_condvar_wait(def_id, self.tcx) {
                        // `Condvar::wait(&self, guard)` returns a guard protecting
                        // the same mutex as `arg1`.
                        if let Some(g_local) = args.get(1).and_then(|a| a.node.place()).map(|p| p.local) {
                            if destination.projection.is_empty() {
                                def_source
                                    .entry(destination.local)
                                    .or_default()
                                    .push(DefSource::Forward { local: g_local });
                            } else {
                                pending_projected.push((
                                    *destination,
                                    g_local,
                                    term.source_info.span,
                                ));
                            }
                        }
                    } else if destination.projection.is_empty()
                        && self
                            .lockguards
                            .contains_key(&LockGuardId::new(self.instance_id, destination.local))
                    {
                        // Custom guard-producing call (e.g. `HandyRwLock::rl(&self)` or
                        // `MutexGuard::map(guard, f)`): if `arg0` is itself a guard,
                        // forward through it to the original lock; otherwise `arg0` is
                        // the custom lock receiver.
                        let arg0_is_guard = self
                            .lockguards
                            .contains_key(&LockGuardId::new(self.instance_id, local));
                        if arg0_is_guard {
                            def_source
                                .entry(destination.local)
                                .or_default()
                                .push(DefSource::Forward { local });
                        } else {
                            def_source.entry(destination.local).or_default().push(
                                DefSource::LockAcquire {
                                    local,
                                    proj: arg_proj,
                                    site_bb,
                                },
                            );
                        }
                    }
                }
            }
        }

        let guard_ids: Vec<LockGuardId> = self.lockguards.keys().copied().collect();
        for guard_id in guard_ids {
            // Projected guards (coroutine-state fields) already have their
            // receiver recorded directly at the lock-acquire site.
            if guard_id.field.is_some() {
                continue;
            }
            if let Some((local, proj, site_bb)) = Self::resolve_guard_receiver(
                &def_source,
                &self.lockguards,
                self.instance_id,
                guard_id.local,
                &mut FxHashSet::default(),
            ) {
                let alias_id = AliasId::with_proj(self.instance_id, local, proj).with_site(site_bb);
                self.lock_objects.insert(guard_id, alias_id);
            }
        }

        // Resolve projected wrapper/condvar-wait guard destinations now that
        // `def_source` covers every basic block in the body.
        for (dest_place, src_local, span) in pending_projected {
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
                    typing_env,
                    dest_place.ty(self.body, self.tcx).ty,
                ),
            };
            let Some(lockguard_ty) = LockGuardTy::from_local_ty(dest_ty, self.tcx) else {
                continue;
            };
            if let Some((recv_local, recv_proj, recv_site_bb)) = Self::resolve_guard_receiver(
                &def_source,
                &self.lockguards,
                self.instance_id,
                src_local,
                &mut FxHashSet::default(),
            ) {
                self.register_projected_guard(
                    &dest_place,
                    recv_local,
                    recv_proj,
                    recv_site_bb,
                    span,
                );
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
    /// guard -> receiver mapping directly.
    fn register_projected_guard(
        &mut self,
        destination: &rustc_middle::mir::Place<'tcx>,
        receiver_local: Local,
        receiver_proj: AliasPath,
        receiver_site_bb: Option<u32>,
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
            AliasId::with_proj(self.instance_id, receiver_local, receiver_proj)
                .with_site(receiver_site_bb),
        );
        log::debug!(
            "[lock-acquire] projected guard local={:?} field={:?} -> receiver local={:?} proj={:?} site_bb={:?}",
            destination.local,
            field,
            receiver_local,
            receiver_proj,
            receiver_site_bb
        );
    }

    /// Resolve a guard local to its acquiring call's receiver operand by walking
    /// guard-forwarding chains (moves, wrapper extracts, `Condvar::wait`
    /// forwards), with cycle detection for loop-carried guards.
    fn resolve_guard_receiver(
        def_source: &FxHashMap<Local, Vec<DefSource>>,
        lockguards: &LockGuardMap<'tcx>,
        instance_id: InstanceId,
        local: Local,
        visiting: &mut FxHashSet<Local>,
    ) -> Option<(Local, AliasPath, Option<u32>)> {
        let defs = def_source.get(&local)?;
        for def in defs {
            match def {
                DefSource::LockAcquire {
                    local,
                    proj,
                    site_bb,
                } => return Some((*local, *proj, *site_bb)),
                DefSource::Borrow { base, proj } => {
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
                        return Some((*base, *proj, None));
                    }
                }
                DefSource::Forward { local: src } => {
                    if visiting.insert(*src) {
                        if let Some(r) = Self::resolve_guard_receiver(
                            def_source,
                            lockguards,
                            instance_id,
                            *src,
                            visiting,
                        ) {
                            return Some(r);
                        }
                        visiting.remove(src);
                    }
                }
            }
        }
        None
    }
}
