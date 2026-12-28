//! Synchronous lock-guard and condition-variable discovery for MIR functions.
//!
//! # Responsibilities
//! - Identifies synchronous lock guards (`std::sync`, `parking_lot`, `spin`
//!   `MutexGuard` / `RwLockReadGuard` / `RwLockWriteGuard`) and `Condvar` locals
//!   (both bare locals and coroutine-saved projected guard slots).
//! - Traces each guard backward through intra-procedural `DefSource` chains
//!   (moves, `Result`/`Option`/`Try::branch`/`PoisonError::into_inner` unwraps,
//!   `Condvar::wait` forwards, and coroutine save/reload slots) to the acquiring
//!   call's lock receiver operand (`AliasId` + optional PTA SSA `site_bb`).
//!
//! # Key Invariants
//! - `def_source` is keyed by canonical [`GuardSlot`] `(Local, Option<u32>)` so
//!   receiver chains survive saving into and reloading from coroutine state slots
//!   (`(*(_1.0) as variant#N).k`).
//! - Analyzable user/workspace helper functions returning a guard are never
//!   misinterpreted as `LockAcquire(arg0)` — their bodies are lowered via
//!   `CirTerminator::Call` and the caller's guard falls back to PTA.
//! - `DefSource::Borrow` only yields a lock receiver when the borrowed place is
//!   itself a recognized sync lock type (never returning a wrapper like
//!   `Option<MutexGuard>` as the lock object).

extern crate rustc_data_structures;
extern crate rustc_hir;
extern crate rustc_span;

use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{Body, Local, Operand, Place, Rvalue, StatementKind, TerminatorKind};
use rustc_middle::ty::{self, Instance, TyCtxt, TyKind, TypingEnv};
use rustc_span::Span;

use pn_backend::ir::AliasPath;

use crate::frontend::api_regex::KeyApiRegex;
use crate::frontend::callgraph::InstanceId;
use crate::frontend::coroutine_layout::{
    CoroutineLayoutResolver, CoroutinePlaceSlot, encode_saved_local,
};
use crate::frontend::crate_scope::CrateExpansionPolicy;
use crate::frontend::mir_utils::place_to_alias_path;
use crate::memory::ownership;
use crate::memory::pointsto::AliasId;
use crate::memory::pta::builder::{compute_const_usize_locals, compute_ssa_eligible_locals};
use crate::util::has_pn_attribute;

/// Canonical intra-procedural slot for tracking guard-receiver dataflow across
/// both plain locals (`None`) and encoded coroutine saved locals
/// (`Some(COROUTINE_SAVED_FIELD_TAG | saved_local)`).
type GuardSlot = (Local, Option<u32>);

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

/// Returns `true` when `def_id` is a built-in synchronous lock-acquisition
/// method from `std`, `core`, `parking_lot`, `lock_api`, or `spin` (excluding
/// user-defined wrapper structs named `*Mutex::lock`).
pub(crate) fn is_builtin_sync_lock_acquire(def_id: DefId, tcx: TyCtxt<'_>) -> bool {
    let krate = tcx.crate_name(def_id.krate);
    matches!(
        krate.as_str(),
        "std" | "core" | "parking_lot" | "lock_api" | "spin"
    ) && ownership::is_lock_acquire(def_id, tcx)
}

/// Returns `true` for standard-library wrapper-unwrapping/forwarding calls
/// commonly chained after `lock()` / `try_lock()` / `read()` / `write()`,
/// including `Result`/`Option` extractors, `?` (`Try::branch`), and
/// `PoisonError::into_inner`.
pub(crate) fn is_guard_wrapper_forward(def_id: DefId, tcx: TyCtxt<'_>) -> bool {
    if ownership::is_wrapper_extract(def_id, tcx) {
        return true;
    }
    let krate = tcx.crate_name(def_id.krate);
    if !matches!(krate.as_str(), "core" | "std") {
        return false;
    }
    let path = tcx.def_path_str(def_id);
    let method = path.rsplit("::").next().unwrap_or("");
    if (path.contains("try_trait::Try") || path.contains("ops::Try")) && method == "branch" {
        return true;
    }
    if path.contains("PoisonError") && method == "into_inner" {
        return true;
    }
    if (path.contains("Result") || path.contains("Option"))
        && matches!(method, "ok_or" | "ok_or_else" | "map_err")
    {
        return true;
    }
    false
}

/// Returns `true` if `ty` (after peeling references and smart pointers `Arc`/`Box`)
/// is a recognized synchronous `Mutex` or `RwLock` type — never a guard or an
/// `Option`/`Result` wrapper.
fn is_sync_lock_ty<'tcx>(tcx: TyCtxt<'tcx>, mut ty: ty::Ty<'tcx>) -> bool {
    for _ in 0..6 {
        match *ty.kind() {
            TyKind::Ref(_, inner, _) => {
                ty = inner;
            }
            TyKind::Adt(adt_def, substs) => {
                let def_id = adt_def.did();
                if has_pn_attribute(tcx, def_id, "pn_mutex")
                    || has_pn_attribute(tcx, def_id, "pn_rwlock")
                {
                    return true;
                }
                let path = tcx.def_path_str(def_id);
                let first_part = path.split('<').next().unwrap_or(&path);
                if first_part == "alloc::sync::Arc"
                    || first_part == "std::sync::Arc"
                    || first_part == "alloc::boxed::Box"
                    || first_part == "std::boxed::Box"
                {
                    if let Some(inner) = substs.types().next() {
                        ty = inner;
                        continue;
                    }
                    return false;
                }
                if first_part.contains("Guard")
                    || first_part.contains("async")
                    || first_part.contains("tokio")
                    || first_part.contains("future")
                    || first_part.contains("loom")
                {
                    return false;
                }
                return first_part.contains("Mutex") || first_part.contains("RwLock");
            }
            _ => return false,
        }
    }
    false
}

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

/// How a guard or guard-wrapper slot obtained its value, used to trace a lock
/// guard back to the receiver operand of its acquiring `lock()/read()/write()` call.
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
    /// `dest = move/copy src` or wrapper extract (`Result::unwrap`, `Try::branch`,
    /// `Condvar::wait`, coroutine save/reload, guard-mapping combinator) forwarding
    /// a guard or lock-result slot.
    Forward { slot: GuardSlot },
    /// `dest = &place` — resolved to `(*base, *proj)` ONLY when `is_lock_place` is
    /// `true` (recognized sync `Mutex`/`RwLock` type), or recursively followed when
    /// `base_slot` is a tracked guard / has a `def_source` chain. Never treats a
    /// non-guard wrapper local (e.g. `Option<MutexGuard>`) as the lock object.
    Borrow {
        base_slot: GuardSlot,
        base: Local,
        proj: AliasPath,
        is_lock_place: bool,
    },
}

pub struct BlockingCollector<'a, 'b, 'tcx> {
    instance_id: InstanceId,
    instance: &'a Instance<'tcx>,
    body: &'b Body<'tcx>,
    tcx: TyCtxt<'tcx>,
    key_api_regex: &'a KeyApiRegex,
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
        key_api_regex: &'a KeyApiRegex,
        expansion_policy: &'a CrateExpansionPolicy,
    ) -> Self {
        let coro_layout = CoroutineLayoutResolver::new(tcx, *instance, body);
        Self {
            instance_id,
            instance,
            body,
            tcx,
            key_api_regex,
            expansion_policy,
            coro_layout,
            lockguards: Default::default(),
            condvars: Default::default(),
            lock_objects: Default::default(),
        }
    }

    fn resolve_place_ty(&self, place: &Place<'tcx>, typing_env: TypingEnv<'tcx>) -> ty::Ty<'tcx> {
        match self
            .coro_layout
            .as_ref()
            .and_then(|cl| cl.resolve_place(self.body, place))
        {
            Some(CoroutinePlaceSlot::SavedLocal { ty, .. }) => ty,
            _ => crate::util::safe_instantiate_mir_ty(
                self.tcx,
                *self.instance,
                typing_env,
                place.ty(self.body, self.tcx).ty,
            ),
        }
    }

    fn canonical_dest_slot(&self, place: &Place<'tcx>) -> Option<GuardSlot> {
        if place.projection.is_empty() {
            Some((place.local, None))
        } else if let Some(CoroutinePlaceSlot::SavedLocal { saved_local, .. }) = self
            .coro_layout
            .as_ref()
            .and_then(|cl| cl.resolve_place(self.body, place))
        {
            Some((place.local, Some(encode_saved_local(saved_local))))
        } else {
            None
        }
    }

    fn canonical_src_slot(&self, place: &Place<'tcx>) -> GuardSlot {
        if place.projection.is_empty() {
            (place.local, None)
        } else if let Some(saved_local) = self
            .coro_layout
            .as_ref()
            .and_then(|cl| cl.resolve_enclosing_saved_local(self.body, place))
        {
            (place.local, Some(encode_saved_local(saved_local)))
        } else {
            (place.local, None)
        }
    }

    fn place_guard_field(&self, place: &Place<'tcx>) -> Option<u32> {
        self.coro_layout
            .as_ref()
            .and_then(|cl| cl.canonical_field(self.body, place))
            .or_else(|| {
                place.projection.iter().rev().find_map(|elem| {
                    if let rustc_middle::mir::ProjectionElem::Field(f, _) = elem {
                        Some(f.as_u32())
                    } else {
                        None
                    }
                })
            })
    }

    fn is_guard_place(&self, place: &Place<'tcx>, typing_env: TypingEnv<'tcx>) -> bool {
        let field = if place.projection.is_empty() {
            None
        } else {
            self.place_guard_field(place)
        };
        if self
            .lockguards
            .contains_key(&LockGuardId::with_field(self.instance_id, place.local, field))
        {
            return true;
        }
        let ty = self.resolve_place_ty(place, typing_env);
        LockGuardTy::from_local_ty(ty, self.tcx).is_some()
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
                    if self.key_api_regex.is_condvar_type(&path) {
                        log::debug!(
                            "[condvar-detect] config match: instance={:?} local={:?} ty={} path={} span={:?}",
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

    /// For every collected guard, walk backward through moves, `Result`/`Option`/
    /// `Try::branch` extractors, coroutine save/reload slots, and `Condvar::wait`
    /// forwards to the acquiring `lock()` call and record its receiver operand
    /// (`arg0` place + optional SSA site bb) directly for PTA resolution. Guards
    /// whose acquiring call cannot be found (e.g. returned from an analyzable
    /// user helper) are left out so the consumer falls back to PTA on the guard.
    fn resolve_lock_objects(&mut self) {
        let typing_env =
            TypingEnv::post_analysis_no_rigid_aliases(self.tcx, self.instance.def_id());
        let ssa_eligible_locals =
            compute_ssa_eligible_locals(self.tcx, self.body, *self.instance, typing_env);
        let const_usize_locals = compute_const_usize_locals(self.tcx, self.body, typing_env);

        // Keep all definitions per slot so loop-carried guards (defined by both
        // initial `lock().unwrap()` and `Condvar::wait(...)`) and coroutine-reloaded
        // guards preserve their original acquire chain.
        let mut def_source: FxHashMap<GuardSlot, Vec<DefSource>> = FxHashMap::default();

        // Defer projected guard destinations (e.g. coroutine-state fields assigned
        // by `Mutex::lock().unwrap()` or `if let Ok(g)`) until `def_source` covers
        // every basic block.
        let mut pending_projected: Vec<(Place<'tcx>, GuardSlot, Span)> = Vec::new();

        for (bb_idx, bb) in self.body.basic_blocks.iter_enumerated() {
            let bb_u32 = bb_idx.as_u32();
            for stmt in &bb.statements {
                if let StatementKind::Assign(boxed) = &stmt.kind {
                    let (place, rvalue) = &**boxed;
                    if let Rvalue::Use(Operand::Move(src) | Operand::Copy(src), _) = rvalue {
                        let src_slot = self.canonical_src_slot(src);
                        if let Some(dest_slot) = self.canonical_dest_slot(place) {
                            def_source
                                .entry(dest_slot)
                                .or_default()
                                .push(DefSource::Forward { slot: src_slot });
                        }
                        if !place.projection.is_empty() {
                            pending_projected.push((*place, src_slot, stmt.source_info.span));
                        }
                    } else if place.projection.is_empty()
                        && let Rvalue::Ref(_, _, borrow) = rvalue
                    {
                        let proj = place_to_alias_path(
                            self.tcx,
                            self.body,
                            *self.instance,
                            typing_env,
                            borrow,
                            &const_usize_locals,
                            self.expansion_policy,
                        );
                        let borrow_ty = self.resolve_place_ty(borrow, typing_env);
                        let is_lock_place = is_sync_lock_ty(self.tcx, borrow_ty);
                        let base_slot = self.canonical_src_slot(borrow);
                        def_source
                            .entry((place.local, None))
                            .or_default()
                            .push(DefSource::Borrow {
                                base_slot,
                                base: borrow.local,
                                proj,
                                is_lock_place,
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
                let dest_slot = self.canonical_dest_slot(destination);
                let arg0_place = args.first().and_then(|a| a.node.place());
                let is_expandable =
                    self.expansion_policy
                        .should_expand_def(self.tcx, def_id, self.key_api_regex);

                if let Some(arg_place) = arg0_place {
                    let local = arg_place.local;
                    let arg0_slot = self.canonical_src_slot(&arg_place);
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

                    if is_builtin_sync_lock_acquire(def_id, self.tcx)
                        || (ownership::is_lock_acquire(def_id, self.tcx) && !is_expandable)
                    {
                        if let Some(ds) = dest_slot {
                            def_source.entry(ds).or_default().push(DefSource::LockAcquire {
                                local,
                                proj: arg_proj,
                                site_bb,
                            });
                        }
                        if !destination.projection.is_empty() {
                            self.register_projected_guard(
                                destination,
                                local,
                                arg_proj,
                                site_bb,
                                term.source_info.span,
                            );
                        }
                    } else if is_guard_wrapper_forward(def_id, self.tcx) {
                        if let Some(ds) = dest_slot {
                            def_source
                                .entry(ds)
                                .or_default()
                                .push(DefSource::Forward { slot: arg0_slot });
                        }
                        if !destination.projection.is_empty() {
                            pending_projected.push((*destination, arg0_slot, term.source_info.span));
                        }
                    } else if ownership::is_condvar_wait(def_id, self.tcx) {
                        // `Condvar::wait(&self, guard)` returns a guard protecting
                        // the same mutex as `arg1`.
                        if let Some(g_place) = args.get(1).and_then(|a| a.node.place()) {
                            let g_slot = self.canonical_src_slot(&g_place);
                            if let Some(ds) = dest_slot {
                                def_source
                                    .entry(ds)
                                    .or_default()
                                    .push(DefSource::Forward { slot: g_slot });
                            }
                            if !destination.projection.is_empty() {
                                pending_projected.push((
                                    *destination,
                                    g_slot,
                                    term.source_info.span,
                                ));
                            }
                        }
                    } else {
                        let dest_ty = self.resolve_place_ty(destination, typing_env);
                        if let Some(lockguard_ty) = LockGuardTy::from_local_ty(dest_ty, self.tcx) {
                            if is_expandable {
                                // Analyzable user/workspace helper returning a guard: its body
                                // will be lowered via `CirTerminator::Call`, so do NOT record
                                // `arg0` as the lock receiver. Still register projected coroutine
                                // guard slots in `self.lockguards` so `Drop` lowers to `LockRelease`.
                                if !destination.projection.is_empty() {
                                    let field = self.place_guard_field(destination);
                                    let guard_id = LockGuardId::with_field(
                                        self.instance_id,
                                        destination.local,
                                        field,
                                    );
                                    self.lockguards.insert(
                                        guard_id,
                                        LockGuardInfo::new(lockguard_ty, term.source_info.span),
                                    );
                                }
                            } else {
                                // External non-expanded guard-producing call (e.g.
                                // `HandyRwLock::rl(&self)` or `MutexGuard::map(guard, f)`):
                                // forward through `arg0` if it is itself a guard; otherwise
                                // treat `arg0` as the custom lock receiver.
                                let arg0_is_guard = self.is_guard_place(&arg_place, typing_env);
                                if arg0_is_guard {
                                    if let Some(ds) = dest_slot {
                                        def_source
                                            .entry(ds)
                                            .or_default()
                                            .push(DefSource::Forward { slot: arg0_slot });
                                    }
                                    if !destination.projection.is_empty() {
                                        pending_projected.push((
                                            *destination,
                                            arg0_slot,
                                            term.source_info.span,
                                        ));
                                    }
                                } else {
                                    if let Some(ds) = dest_slot {
                                        def_source.entry(ds).or_default().push(
                                            DefSource::LockAcquire {
                                                local,
                                                proj: arg_proj,
                                                site_bb,
                                            },
                                        );
                                    }
                                    if !destination.projection.is_empty() {
                                        self.register_projected_guard(
                                            destination,
                                            local,
                                            arg_proj,
                                            site_bb,
                                            term.source_info.span,
                                        );
                                    }
                                }
                            }
                        }
                    }
                } else if !destination.projection.is_empty() {
                    // Zero-arg helper returning a guard into a projected coroutine slot.
                    let dest_ty = self.resolve_place_ty(destination, typing_env);
                    if let Some(lockguard_ty) = LockGuardTy::from_local_ty(dest_ty, self.tcx) {
                        let field = self.place_guard_field(destination);
                        let guard_id =
                            LockGuardId::with_field(self.instance_id, destination.local, field);
                        self.lockguards.insert(
                            guard_id,
                            LockGuardInfo::new(lockguard_ty, term.source_info.span),
                        );
                    }
                }
            }
        }

        let guard_ids: Vec<LockGuardId> = self.lockguards.keys().copied().collect();
        for guard_id in guard_ids {
            // Projected guards (coroutine-state fields) already registered directly
            // at an acquiring call keep their receiver; others resolve below.
            if guard_id.field.is_some() {
                continue;
            }
            if let Some((local, proj, site_bb)) = Self::resolve_guard_receiver(
                &def_source,
                &self.lockguards,
                self.instance_id,
                (guard_id.local, None),
                &mut FxHashSet::default(),
            ) {
                let alias_id = AliasId::with_proj(self.instance_id, local, proj).with_site(site_bb);
                self.lock_objects.insert(guard_id, alias_id);
            }
        }

        // Resolve projected wrapper/condvar-wait/assign guard destinations now that
        // `def_source` covers every basic block in the body.
        for (dest_place, src_slot, span) in pending_projected {
            let dest_ty = self.resolve_place_ty(&dest_place, typing_env);
            let Some(lockguard_ty) = LockGuardTy::from_local_ty(dest_ty, self.tcx) else {
                continue;
            };
            if let Some((recv_local, recv_proj, recv_site_bb)) = Self::resolve_guard_receiver(
                &def_source,
                &self.lockguards,
                self.instance_id,
                src_slot,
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
                let field = self.place_guard_field(&dest_place);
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
        destination: &Place<'tcx>,
        receiver_local: Local,
        receiver_proj: AliasPath,
        receiver_site_bb: Option<u32>,
        span: Span,
    ) {
        let typing_env =
            TypingEnv::post_analysis_no_rigid_aliases(self.tcx, self.instance.def_id());
        let field = self.place_guard_field(destination);
        let dest_ty = self.resolve_place_ty(destination, typing_env);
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

    /// Resolve a guard slot to its acquiring call's receiver operand by walking
    /// guard-forwarding chains (moves, wrapper extracts, coroutine save/reload
    /// slots, `Condvar::wait` forwards), with cycle detection for loop-carried guards.
    fn resolve_guard_receiver(
        def_source: &FxHashMap<GuardSlot, Vec<DefSource>>,
        lockguards: &LockGuardMap<'tcx>,
        instance_id: InstanceId,
        slot: GuardSlot,
        visiting: &mut FxHashSet<GuardSlot>,
    ) -> Option<(Local, AliasPath, Option<u32>)> {
        let defs = def_source.get(&slot)?;
        for def in defs {
            match def {
                DefSource::LockAcquire {
                    local,
                    proj,
                    site_bb,
                } => return Some((*local, *proj, *site_bb)),
                DefSource::Borrow {
                    base_slot,
                    base,
                    proj,
                    is_lock_place,
                } => {
                    if *is_lock_place {
                        return Some((*base, *proj, None));
                    }
                    let is_tracked_guard = lockguards.contains_key(&LockGuardId::with_field(
                        instance_id,
                        base_slot.0,
                        base_slot.1,
                    ));
                    if (is_tracked_guard || def_source.contains_key(base_slot))
                        && visiting.insert(*base_slot)
                    {
                        if let Some(r) = Self::resolve_guard_receiver(
                            def_source,
                            lockguards,
                            instance_id,
                            *base_slot,
                            visiting,
                        ) {
                            return Some(r);
                        }
                        visiting.remove(base_slot);
                    }
                }
                DefSource::Forward { slot: src } => {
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
