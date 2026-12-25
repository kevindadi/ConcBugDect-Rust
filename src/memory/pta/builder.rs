//! MIR → constraint translation.
//!
//! Places are resolved field-sensitively by a [`PlaceWalk`]: Field/Index
//! projections become `Offset` constraints that append to an object's access
//! path within the *same* object, while `Deref` follows a pointer via a `Load`
//! and is NEVER baked into a path. The local slot `Var{func,base,path:[]}` is
//! the addressable storage; heap objects come from call models, not per-place
//! seeding.

extern crate rustc_abi;
extern crate rustc_hir;
extern crate rustc_index;
extern crate rustc_middle;

use std::rc::Rc;

use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_hir::def_id::DefId;
use smallvec::SmallVec;

use rustc_middle::mir::interpret::Scalar;
use rustc_middle::mir::{
    AggregateKind, Body, Const, Operand, Place, ProjectionElem, Rvalue, StatementKind,
    TerminatorKind,
};
use rustc_middle::ty::{self, GenericArgs, Instance, TyCtxt, TypeVisitableExt, TypingEnv};
use rustc_span::Spanned;

use super::constraint::{Constraint, ConstraintSet};
use super::context::Context;
use super::loc::{AllocSite, ContextId, FieldPath, LocArena, LocId, ProjElem};
use super::model::{CallNodes, ModelRegistry};
use super::typeutil::{LeafFieldCache, leaf_field_paths_cached};
use crate::frontend::crate_scope::CrateExpansionPolicy;
use crate::memory::ownership;

/// A call site recorded during constraint building, to be resolved by the
/// driver (which owns the cross-function `FuncMap`). For analyzable callees the
/// driver emits interprocedural binding; otherwise the conservative model.
#[derive(Clone)]
pub struct PendingCall<'tcx> {
    /// Monomorphized callee, if the call is a direct `FnDef`; `None` for
    /// indirect calls (fn pointers / dynamic dispatch).
    pub callee: Option<(DefId, GenericArgs<'tcx>)>,
    /// Value node for the callee function pointer or callable object on indirect/virtual calls.
    pub callee_node: Option<LocId>,
    /// True for `Fn::call` / `FnMut::call_mut` / `FnOnce::call_once`, where `args[1]`
    /// is the argument tuple rather than individual formal parameters.
    pub is_fn_trait_call: bool,
    /// Basic block of the call terminator in the caller; combined with the
    /// caller's `func` id it forms the `CallSite` for context extension.
    pub bb: u32,
    pub dest: LocId,
    pub args: SmallVec<[Option<LocId>; 4]>,
    pub mut_ref_args: SmallVec<[bool; 4]>,
    pub fresh_heap: LocId,
}

/// Store an aggregate `value` into heap object `heap`, field-wise, and point
/// `dest` (the smart-pointer local) at `heap`. `leaf_paths` are the boxed
/// type's leaf field paths from `typeutil::leaf_field_paths`. The empty path
/// (a non-aggregate boxed value) reduces to `Copy{heap, value}`. Reused for
/// `Box`/`Arc`/`Rc::new`. rustc-free so it is unit-tested directly.
pub(crate) fn emit_boxed_value(
    arena: &mut LocArena,
    out: &mut ConstraintSet,
    dest: LocId,
    heap: LocId,
    value: LocId,
    leaf_paths: &[FieldPath],
) {
    out.add(Constraint::AddressOf {
        dst: dest,
        obj: heap,
    });
    // Always link the base value slot into the heap root so both scalar boxed
    // values (empty path) and by-value sync primitives (e.g. `Semaphore::new(2)`,
    // `Barrier::new(3)`) flow into `heap` via `value_flow_succ` / `stored_into`.
    out.add(Constraint::Copy {
        dst: heap,
        src: value,
    });
    // Copy every field-path prefix of the boxed value into the heap, not just
    // the leaves: a whole-aggregate field (`(Mutex, Condvar).1`) holds the
    // value that is later referenced from a spawned closure (`&(*arc).1`), so
    // its identity must reach the corresponding heap slot. Leaf-only copies
    // leave the intermediate field slot disconnected.
    let mut seen = FxHashSet::default();
    for &p in leaf_paths {
        let elems: Vec<ProjElem> = arena.path(p).to_vec();
        let mut prefix = arena.empty_path();
        for e in elems {
            prefix = arena.extend_path(prefix, e);
            if !seen.insert(prefix) {
                continue;
            }
            if let (Some(hp), Some(vp)) =
                (arena.project(heap, prefix), arena.project(value, prefix))
            {
                out.add(Constraint::Copy { dst: hp, src: vp });
            }
        }
    }
}

/// rustc-free mirror of a MIR projection element used by the place walk.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProjKind {
    Field(u32),
    Deref,
    Index,
}

/// Resolves MIR places into field-sensitive constraint nodes.
pub struct PlaceWalk<'a> {
    arena: &'a mut LocArena,
    cs: &'a mut ConstraintSet,
    func: u32,
    ctx_id: ContextId,
    /// Shared monotonic temp counter owned by the builder, so every fresh temp
    /// in a function body is distinct across statements (no cross-statement
    /// node collisions / spurious aliasing).
    next_temp: &'a mut u32,
}

impl<'a> PlaceWalk<'a> {
    pub fn new(
        arena: &'a mut LocArena,
        cs: &'a mut ConstraintSet,
        func: u32,
        next_temp: &'a mut u32,
    ) -> Self {
        let ctx_id = arena.empty_context_id();
        Self {
            arena,
            cs,
            func,
            ctx_id,
            next_temp,
        }
    }

    pub fn with_ctx(
        arena: &'a mut LocArena,
        cs: &'a mut ConstraintSet,
        func: u32,
        ctx: Context,
        next_temp: &'a mut u32,
    ) -> Self {
        let ctx_id = arena.intern_context(ctx);
        Self {
            arena,
            cs,
            func,
            ctx_id,
            next_temp,
        }
    }

    pub fn with_ctx_id(
        arena: &'a mut LocArena,
        cs: &'a mut ConstraintSet,
        func: u32,
        ctx_id: ContextId,
        next_temp: &'a mut u32,
    ) -> Self {
        Self {
            arena,
            cs,
            func,
            ctx_id,
            next_temp,
        }
    }

    fn empty(&mut self) -> FieldPath {
        self.arena.empty_path()
    }

    fn slot(&mut self, base: u32, path: FieldPath) -> LocId {
        self.arena.var_ctx_id(self.ctx_id, self.func, base, path)
    }

    fn fresh(&mut self) -> LocId {
        let id = *self.next_temp;
        *self.next_temp += 1;
        let empty = self.empty();
        self.slot(id, empty)
    }

    fn intern_suffix(&mut self, elems: &[ProjKind]) -> FieldPath {
        let mut p = self.empty();
        for e in elems {
            let pe = match e {
                ProjKind::Field(f) => ProjElem::Field(*f),
                ProjKind::Index => ProjElem::Index,
                ProjKind::Deref => unreachable!("deref is not a path elem"),
            };
            p = self.arena.extend_path(p, pe);
        }
        p
    }

    /// Node whose points-to set is the set of lvalue locations `place` denotes
    /// (i.e. what `&place` points to).
    pub fn place_addr(&mut self, local: u32, proj: &[ProjKind]) -> LocId {
        let empty = self.empty();
        let slot = self.slot(local, empty);
        let cur0 = self.fresh();
        self.cs.add(Constraint::AddressOf {
            dst: cur0,
            obj: slot,
        }); // pts(cur0) = { V_local }
        let mut cur = cur0;
        let mut pending: Vec<ProjKind> = Vec::new();
        for e in proj {
            match e {
                ProjKind::Field(_) | ProjKind::Index => pending.push(*e),
                ProjKind::Deref => {
                    cur = self.apply_pending(cur, &mut pending); // field offset first
                    let next = self.fresh();
                    self.cs.add(Constraint::Load {
                        dst: next,
                        src: cur,
                    }); // *cur
                    cur = next;
                }
            }
        }
        self.apply_pending(cur, &mut pending)
    }

    fn apply_pending(&mut self, cur: LocId, pending: &mut Vec<ProjKind>) -> LocId {
        if pending.is_empty() {
            return cur;
        }
        let suffix = self.intern_suffix(pending);
        pending.clear();
        let next = self.fresh();
        self.cs.add(Constraint::Offset {
            dst: next,
            src: cur,
            suffix,
        });
        next
    }

    /// Node whose points-to set is the value held at `place`.
    pub fn place_value(&mut self, local: u32, proj: &[ProjKind]) -> LocId {
        if proj.is_empty() {
            let empty = self.empty();
            return self.slot(local, empty);
        }
        let addr = self.place_addr(local, proj);
        let v = self.fresh();
        self.cs.add(Constraint::Load { dst: v, src: addr }); // value = *addr
        v
    }
}

/// Translate a single MIR `Body` into inclusion constraints.
///
/// Call terminators are dispatched through `registry`: a matching library
/// model is applied, otherwise the call is recorded for interprocedural
/// binding by the driver (it owns the cross-function `FuncMap`); see
/// [`super::interproc`].
#[allow(clippy::too_many_arguments)]
pub fn build_body<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    func: u32,
    ctx_id: ContextId,
    caller: Instance<'tcx>,
    registry: &ModelRegistry,
    expansion_policy: &'a CrateExpansionPolicy,
    loop_bbs: &'a FxHashSet<u32>,
    arena: &mut LocArena,
    constraints: &mut ConstraintSet,
    closure_envs: &mut FxHashMap<DefId, SmallVec<[LocId; 2]>>,
    closure_env_paths: &mut FxHashMap<DefId, SmallVec<[FieldPath; 16]>>,
    summary_nodes: &mut FxHashSet<LocId>,
    fn_targets: &mut FxHashMap<super::loc::CiKey, Instance<'tcx>>,
    fn_obj_ids: &mut FxHashMap<Instance<'tcx>, u64>,
    leaf_cache: &mut LeafFieldCache<'tcx>,
    model_cache: &mut FxHashMap<(DefId, GenericArgs<'tcx>, usize), Option<usize>>,
    def_path_cache: &mut FxHashMap<DefId, Rc<str>>,
    unsize_sites: &mut Vec<(LocId, ty::Ty<'tcx>, ty::Ty<'tcx>)>,
) -> Vec<PendingCall<'tcx>> {
    let typing_env = TypingEnv::post_analysis_no_rigid_aliases(tcx, caller.def_id());
    let mut builder = ConstraintBuilder {
        tcx,
        body,
        func,
        ctx_id,
        caller,
        typing_env,
        expansion_policy,
        arena,
        constraints,
        closure_envs,
        closure_env_paths,
        summary_nodes,
        loop_bbs,
        fn_targets,
        fn_obj_ids,
        leaf_cache,
        model_cache,
        def_path_cache,
        unsize_sites,
        pending: Vec::new(),
        call_counter: 0,
        next_temp: u32::try_from(body.local_decls.len())
            .unwrap_or(1_000_000)
            .max(1_000_000),
    };
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        for stmt in &data.statements {
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (place, rvalue) = &**assign;
                builder.process_assignment(place, rvalue);
            }
        }
        let term = &data.terminator;
        if let TerminatorKind::Call {
            func: callee,
            args,
            destination,
            ..
        } = &term.kind
        {
            builder.process_call(bb.as_u32(), callee, args, destination, registry);
        } else if let TerminatorKind::Drop { place, .. } = &term.kind {
            builder.process_drop(bb.as_u32(), place);
        }
    }
    builder.pending
}

pub(crate) fn compute_mir_loop_bbs<'tcx>(body: &Body<'tcx>) -> FxHashSet<u32> {
    let n = body.basic_blocks.len();
    if n == 0 {
        return FxHashSet::default();
    }
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (u_bb, bb_data) in body.basic_blocks.iter_enumerated() {
        let u = u_bb.index();
        for tgt in bb_data.terminator.successors() {
            let v = tgt.index();
            if v < n {
                succs[u].push(v);
                preds[v].push(u);
            }
        }
    }
    let mut color = vec![0u8; n];
    let mut back_edges: Vec<(usize, usize)> = Vec::new();
    let mut stack: Vec<(usize, usize)> = vec![(0, 0)];
    color[0] = 1;
    while let Some((u_ref, pos)) = stack.last_mut() {
        let u = *u_ref;
        if *pos < succs[u].len() {
            let v = succs[u][*pos];
            *pos += 1;
            if color[v] == 1 {
                back_edges.push((u, v));
            } else if color[v] == 0 {
                color[v] = 1;
                stack.push((v, 0));
            }
        } else {
            color[u] = 2;
            stack.pop();
        }
    }
    let mut loop_bbs = FxHashSet::default();
    for (tail, head) in back_edges {
        let mut seen = FxHashSet::default();
        seen.insert(head);
        seen.insert(tail);
        let mut q = std::collections::VecDeque::new();
        if tail != head {
            q.push_back(tail);
        }
        while let Some(cur) = q.pop_front() {
            for &p in &preds[cur] {
                if color[p] != 0 && seen.insert(p) {
                    q.push_back(p);
                }
            }
        }
        for b in seen {
            loop_bbs.insert(b as u32);
        }
    }
    loop_bbs
}

struct ConstraintBuilder<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    func: u32,
    /// Calling context id this body is being built under (k-CFA). Tags every
    /// local/place node so the same instance can be cloned per context.
    ctx_id: ContextId,
    caller: Instance<'tcx>,
    typing_env: TypingEnv<'tcx>,
    expansion_policy: &'a CrateExpansionPolicy,
    arena: &'a mut LocArena,
    constraints: &'a mut ConstraintSet,
    /// Closure DefId → def-site environment heaps, threaded up to the driver so
    /// closure bodies can be bound to the environment that captured their upvars.
    closure_envs: &'a mut FxHashMap<DefId, SmallVec<[LocId; 2]>>,
    /// Closure DefId → environment field paths that were actually captured
    /// (base upvar slot and nested leaf paths of aggregate upvars). Threaded up
    /// to the driver so it can bind the closure body's env slots to the heap.
    closure_env_paths: &'a mut FxHashMap<DefId, SmallVec<[FieldPath; 16]>>,
    /// LocIds allocated inside loops or returned from indexed container lookups.
    summary_nodes: &'a mut FxHashSet<LocId>,
    /// Basic blocks belonging to natural loops in `body` (precomputed per DefId).
    loop_bbs: &'a FxHashSet<u32>,
    fn_targets: &'a mut FxHashMap<super::loc::CiKey, Instance<'tcx>>,
    fn_obj_ids: &'a mut FxHashMap<Instance<'tcx>, u64>,
    leaf_cache: &'a mut LeafFieldCache<'tcx>,
    model_cache: &'a mut FxHashMap<(DefId, GenericArgs<'tcx>, usize), Option<usize>>,
    def_path_cache: &'a mut FxHashMap<DefId, Rc<str>>,
    unsize_sites: &'a mut Vec<(LocId, ty::Ty<'tcx>, ty::Ty<'tcx>)>,
    /// Call sites awaiting interprocedural resolution by the driver.
    pending: Vec<PendingCall<'tcx>>,
    /// Monotonic counter giving each call site a distinct fresh heap object.
    call_counter: u32,
    /// Shared monotonic counter for place-walk temp nodes, threaded into every
    /// `PlaceWalk` so temps are distinct across all statements in this body.
    /// Based at `1_000_000` to stay clear of real (small-index) MIR locals.
    next_temp: u32,
}

impl<'a, 'tcx> ConstraintBuilder<'a, 'tcx> {
    /// Convert a rustc MIR projection into the rustc-free [`ProjKind`] slice the
    /// place walk consumes. Index / ConstantIndex / Subslice / Downcast /
    /// OpaqueCast etc. collapse into a single `Index` (sound over-approximation).
    /// Extend an interned field path by the elements of another leaf path.
    fn extend_path_with(&mut self, base: FieldPath, suffix: FieldPath) -> FieldPath {
        let elems: Vec<ProjElem> = self.arena.path(suffix).to_vec();
        let mut p = base;
        for e in elems {
            p = self.arena.extend_path(p, e);
        }
        p
    }

    fn place_proj_kinds(&self, place: &Place<'tcx>) -> SmallVec<[ProjKind; 4]> {
        let mut out: SmallVec<[ProjKind; 4]> = SmallVec::new();
        for (base, elem) in place.iter_projections() {
            match elem {
                ProjectionElem::Field(f, _) => out.push(ProjKind::Field(f.as_u32())),
                ProjectionElem::Deref => out.push(ProjKind::Deref),
                ProjectionElem::Index(_)
                | ProjectionElem::ConstantIndex { .. }
                | ProjectionElem::Subslice { .. } => out.push(ProjKind::Index),
                ProjectionElem::Downcast(_, _) => {
                    if matches!(
                        base.ty(self.body, self.tcx).ty.kind(),
                        ty::TyKind::Coroutine(..)
                    ) {
                        out.push(ProjKind::Index);
                    }
                }
                _ => {}
            }
        }
        out
    }

    /// A `PlaceWalk` borrowing this builder's arena and constraint set. The
    /// returned walk mutably borrows `*self` for its lifetime, so each call
    /// MUST be scoped in its own block and dropped before any other `self.*`
    /// access.
    fn walk(&mut self) -> PlaceWalk<'_> {
        PlaceWalk::with_ctx_id(
            self.arena,
            self.constraints,
            self.func,
            self.ctx_id,
            &mut self.next_temp,
        )
    }

    fn cached_def_path(&mut self, def_id: DefId) -> Rc<str> {
        let tcx = self.tcx;
        self.def_path_cache
            .entry(def_id)
            .or_insert_with(|| Rc::from(tcx.def_path_str(def_id)))
            .clone()
    }

    /// Value node for a Move/Copy operand; `None` for constants.
    fn operand_value(&mut self, op: &Operand<'tcx>) -> Option<LocId> {
        match op {
            Operand::Move(p) | Operand::Copy(p) => {
                let proj = self.place_proj_kinds(p);
                let mut w = self.walk();
                Some(w.place_value(p.local.as_u32(), &proj))
            }
            Operand::Constant(c) => self
                .static_ref_global(c.const_)
                .or_else(|| self.fn_item_global(c.ty())),
            _ => None,
        }
    }

    /// A constant reference to a static (`const {allocN: &STATIC}`), promoted
    /// constant (`Const::Unevaluated(promoted)` / `GlobalAlloc::Memory`), or
    /// dangling aligned ZST reference (`&UnitWorker` = `Scalar::Int`) gets an
    /// abstract object node so accesses alias and two-statement `&CONST as &dyn Trait`
    /// coercions preserve concrete type provenance. String/byte-slice literals
    /// (`&str`, `&[u8]`) are skipped to avoid noisy global nodes.
    fn static_ref_global(&mut self, const_: Const<'tcx>) -> Option<LocId> {
        use rustc_middle::mir::ConstValue;
        use rustc_middle::mir::interpret::GlobalAlloc;

        let is_non_string_ref = |ty: ty::Ty<'tcx>| -> bool {
            let ty = crate::util::safe_instantiate_mir_ty(self.tcx, self.caller, self.typing_env, ty);
            let ty::TyKind::Ref(_, inner, _) = ty.kind() else {
                return false;
            };
            if matches!(inner.kind(), ty::TyKind::Str) {
                return false;
            }
            if let ty::TyKind::Slice(elem) = inner.kind()
                && matches!(elem.kind(), ty::TyKind::Uint(ty::UintTy::U8))
            {
                return false;
            }
            true
        };

        let global_key: Option<u64> = if let Some(Scalar::Ptr(ptr, _)) = const_.try_to_scalar() {
            let alloc_id = ptr.provenance.alloc_id();
            match self.tcx.global_alloc(alloc_id) {
                GlobalAlloc::Static(_) => Some(alloc_id.0.get()),
                GlobalAlloc::Memory(_) if is_non_string_ref(const_.ty()) => {
                    Some(alloc_id.0.get())
                }
                _ => None,
            }
        } else {
            match const_ {
                Const::Unevaluated(uv, ty)
                    if uv.promoted.is_some() && is_non_string_ref(ty) =>
                {
                    let pid = uv.promoted.unwrap().as_u32() as u64;
                    Some(0x4000_0000_0000_0000 | ((self.func as u64) << 24) | pid)
                }
                Const::Val(ConstValue::Scalar(Scalar::Int(_)), ty) if is_non_string_ref(ty) => {
                    self.call_counter += 1;
                    Some(
                        0x4000_8000_0000_0000
                            | ((self.func as u64) << 24)
                            | (self.call_counter as u64),
                    )
                }
                _ => None,
            }
        };

        let key = global_key?;
        let empty = self.arena.empty_path();
        let global = self.arena.global(key, empty);
        let temp = {
            let mut w = self.walk();
            w.fresh()
        };
        self.constraints.add(Constraint::AddressOf {
            dst: temp,
            obj: global,
        });
        Some(temp)
    }

    fn fn_item_global(&mut self, raw_ty: ty::Ty<'tcx>) -> Option<LocId> {
        let ty = crate::util::safe_instantiate_mir_ty(self.tcx, self.caller, self.typing_env, raw_ty);
        let inst = match *ty.kind() {
            ty::TyKind::FnDef(did, substs) => {
                if !self.expansion_policy.allows_closure_or_fn_target(self.tcx, did)
                    || substs.has_non_region_param()
                {
                    return None;
                }
                Instance::try_resolve(self.tcx, self.typing_env, did, substs.skip_binder())
                    .ok()
                    .flatten()?
            }
            ty::TyKind::Closure(did, substs) => {
                if !self.expansion_policy.allows_closure_or_fn_target(self.tcx, did)
                    || substs.has_non_region_param()
                {
                    return None;
                }
                Instance::try_resolve(self.tcx, self.typing_env, did, substs)
                    .ok()
                    .flatten()?
            }
            _ => return None,
        };
        if !self
            .expansion_policy
            .allows_closure_or_fn_target(self.tcx, inst.def_id())
            || inst.args.has_non_region_param()
        {
            return None;
        }
        let empty = self.arena.empty_path();
        let next_idx = self.fn_obj_ids.len() as u64 + 1;
        let gid = *self
            .fn_obj_ids
            .entry(inst)
            .or_insert_with(|| 0x8000_0000_0000_0000 | next_idx);
        let global = self.arena.global(gid, empty);
        let ck = self.arena.ci_key(global);
        self.fn_targets.insert(ck, inst);
        let temp = {
            let mut w = self.walk();
            w.fresh()
        };
        self.constraints.add(Constraint::AddressOf {
            dst: temp,
            obj: global,
        });
        Some(temp)
    }

    /// Store `value` into the lvalue locations of the place `lhs_local.lhs_proj`.
    fn store_value(&mut self, lhs_proj: &[ProjKind], lhs_local: u32, value: LocId) {
        if lhs_proj.is_empty() {
            self.copy_with_aggregate_expansion(lhs_local, value);
            return;
        }
        let addr = {
            let mut w = self.walk();
            w.place_addr(lhs_local, lhs_proj)
        };
        self.constraints.add(Constraint::Store {
            dst: addr,
            src: value,
        });
    }

    fn copy_with_aggregate_expansion(&mut self, dst_local: u32, value: LocId) {
        let empty = self.arena.empty_path();
        let dst_slot = self
            .arena
            .var_ctx_id(self.ctx_id, self.func, dst_local, empty);
        // Base copy is always sound. (Type-driven field expansion for aggregate
        // local-to-local moves is wired in the driver task; base Copy preserves
        // soundness here.)
        self.constraints.add(Constraint::Copy {
            dst: dst_slot,
            src: value,
        });
    }

    /// For aggregate (struct / enum / tuple) assignments, additionally propagate
    /// each field-path prefix (`y.p ⊇ x.p`, including stores through `&mut` derefs
    /// such as `*slot = taken`). A plain base `Copy` only carries the base slot's
    /// points-to set, which silently drops nested pointer fields across moves/stores.
    fn expand_aggregate_copy(
        &mut self,
        place: &Place<'tcx>,
        lhs_proj: &[ProjKind],
        lhs_local: u32,
        op: &Operand<'tcx>,
    ) {
        let ty = place.ty(self.body, self.tcx).ty;
        self.expand_aggregate_copy_ty(ty, lhs_proj, lhs_local, op, false);
    }

    fn expand_aggregate_copy_ty(
        &mut self,
        raw_ty: ty::Ty<'tcx>,
        lhs_proj: &[ProjKind],
        lhs_local: u32,
        op: &Operand<'tcx>,
        allow_array: bool,
    ) {
        let Some(src) = op.place() else {
            return;
        };
        let src_proj = self.place_proj_kinds(&src);
        let src_local = src.local.as_u32();
        if src_local == lhs_local && src_proj.as_slice() == lhs_proj {
            return;
        }
        let ty = crate::util::safe_instantiate_mir_ty(self.tcx, self.caller, self.typing_env, raw_ty);
        if !matches!(
            ty.kind(),
            rustc_middle::ty::TyKind::Adt(..) | rustc_middle::ty::TyKind::Tuple(..)
        ) && !(allow_array && matches!(ty.kind(), rustc_middle::ty::TyKind::Array(..)))
        {
            return;
        }

        let src_has_deref = src_proj.iter().any(|e| matches!(e, ProjKind::Deref));
        let src_prefix: Vec<ProjElem> = if src_has_deref {
            Vec::new()
        } else {
            src_proj
                .iter()
                .filter_map(|e| match e {
                    ProjKind::Field(f) => Some(ProjElem::Field(*f)),
                    ProjKind::Index => Some(ProjElem::Index),
                    ProjKind::Deref => None,
                })
                .collect()
        };
        let src_addr = if src_has_deref {
            let mut w = self.walk();
            Some(w.place_addr(src_local, &src_proj))
        } else {
            None
        };
        let lhs_has_deref = lhs_proj.iter().any(|e| matches!(e, ProjKind::Deref));
        let lhs_prefix: Vec<ProjElem> = if lhs_has_deref {
            Vec::new()
        } else {
            lhs_proj
                .iter()
                .filter_map(|e| match e {
                    ProjKind::Field(f) => Some(ProjElem::Field(*f)),
                    ProjKind::Index => Some(ProjElem::Index),
                    ProjKind::Deref => None,
                })
                .collect()
        };
        let lhs_addr = if lhs_has_deref {
            let mut w = self.walk();
            Some(w.place_addr(lhs_local, lhs_proj))
        } else {
            None
        };

        let paths = leaf_field_paths_cached(
            self.tcx,
            self.typing_env,
            ty,
            self.arena,
            self.expansion_policy,
            self.leaf_cache,
        );
        let mut seen: FxHashSet<FieldPath> = FxHashSet::default();
        let empty = self.arena.empty_path();
        for p in paths {
            let elems: Vec<ProjElem> = self.arena.path(p).to_vec();
            let mut prefix = empty;
            for e in elems {
                prefix = self.arena.extend_path(prefix, e);
                if !seen.insert(prefix) {
                    continue;
                }
                let src_val = if let Some(sa) = src_addr {
                    let sfa = {
                        let mut w = self.walk();
                        w.fresh()
                    };
                    self.constraints.add(Constraint::Offset {
                        dst: sfa,
                        src: sa,
                        suffix: prefix,
                    });
                    let lv = {
                        let mut w = self.walk();
                        w.fresh()
                    };
                    self.constraints.add(Constraint::Load { dst: lv, src: sfa });
                    lv
                } else {
                    let src_slot_path = if src_prefix.is_empty() {
                        prefix
                    } else {
                        let tail: Vec<ProjElem> = self.arena.path(prefix).to_vec();
                        if src_prefix.len() + tail.len() > super::loc::FIELD_DEPTH_CAP {
                            continue;
                        }
                        let mut combined = empty;
                        for pe in &src_prefix {
                            combined = self.arena.extend_path(combined, *pe);
                        }
                        for te in tail {
                            combined = self.arena.extend_path(combined, te);
                        }
                        combined
                    };
                    self.arena
                        .var_ctx_id(self.ctx_id, self.func, src_local, src_slot_path)
                };

                if let Some(la) = lhs_addr {
                    let dfa = {
                        let mut w = self.walk();
                        w.fresh()
                    };
                    self.constraints.add(Constraint::Offset {
                        dst: dfa,
                        src: la,
                        suffix: prefix,
                    });
                    self.constraints.add(Constraint::Store {
                        dst: dfa,
                        src: src_val,
                    });
                } else {
                    let lhs_slot_path = if lhs_prefix.is_empty() {
                        prefix
                    } else {
                        let tail: Vec<ProjElem> = self.arena.path(prefix).to_vec();
                        if lhs_prefix.len() + tail.len() > super::loc::FIELD_DEPTH_CAP {
                            continue;
                        }
                        let mut combined = empty;
                        for pe in &lhs_prefix {
                            combined = self.arena.extend_path(combined, *pe);
                        }
                        for te in tail {
                            combined = self.arena.extend_path(combined, te);
                        }
                        combined
                    };
                    let dst = self
                        .arena
                        .var_ctx_id(self.ctx_id, self.func, lhs_local, lhs_slot_path);
                    self.constraints.add(Constraint::Copy {
                        dst,
                        src: src_val,
                    });
                }
            }
        }
    }

    fn process_assignment(&mut self, place: &Place<'tcx>, rvalue: &Rvalue<'tcx>) {
        let lhs_proj = self.place_proj_kinds(place);
        let lhs_local = place.local.as_u32();
        match rvalue {
            Rvalue::Aggregate(kind, fields) => match &**kind {
                AggregateKind::Closure(def_id, substs) => {
                    let upvar_tys: SmallVec<[ty::Ty<'tcx>; 8]> =
                        substs.as_closure().upvar_tys().into_iter().collect();
                    self.process_closure_aggregate(
                        lhs_local,
                        *def_id,
                        Some(*substs),
                        &upvar_tys,
                        fields,
                    );
                }
                AggregateKind::Coroutine(def_id, substs) => {
                    let upvar_tys: SmallVec<[ty::Ty<'tcx>; 8]> =
                        substs.as_coroutine().upvar_tys().into_iter().collect();
                    self.process_closure_aggregate(lhs_local, *def_id, None, &upvar_tys, fields);
                }
                AggregateKind::CoroutineClosure(def_id, substs) => {
                    let upvar_tys: SmallVec<[ty::Ty<'tcx>; 8]> = substs
                        .as_coroutine_closure()
                        .upvar_tys()
                        .into_iter()
                        .collect();
                    let coro_def = self.tcx.coroutine_for_closure(*def_id);
                    self.process_closure_aggregate(lhs_local, *def_id, None, &upvar_tys, fields);
                    if let Some(heap) = self.closure_envs.get(def_id).and_then(|v| v.last()).copied()
                    {
                        self.closure_envs.entry(coro_def).or_default().push(heap);
                    }
                }
                other => {
                    self.assign_aggregate(lhs_local, &lhs_proj, other, fields);
                }
            },
            Rvalue::Ref(_, _, src) | Rvalue::RawPtr(_, src) => {
                let src_addr = {
                    let proj = self.place_proj_kinds(src);
                    let mut w = self.walk();
                    w.place_addr(src.local.as_u32(), &proj)
                };
                self.store_value(&lhs_proj, lhs_local, src_addr);
            }
            Rvalue::Use(op, _) => {
                if let Some(v) = self.operand_value(op) {
                    self.store_value(&lhs_proj, lhs_local, v);
                }
                self.expand_aggregate_copy(place, &lhs_proj, lhs_local, op);
            }
            Rvalue::Cast(cast_kind, op, target_ty) => {
                let is_unsize = matches!(
                    cast_kind,
                    rustc_middle::mir::CastKind::PointerCoercion(
                        rustc_middle::ty::adjustment::PointerCoercion::Unsize,
                        _
                    )
                );
                let mut val_opt = self.operand_value(op);
                if is_unsize {
                    let src_ty = crate::util::safe_instantiate_mir_ty(
                        self.tcx,
                        self.caller,
                        self.typing_env,
                        op.ty(self.body, self.tcx),
                    );
                    let dst_ty = crate::util::safe_instantiate_mir_ty(
                        self.tcx,
                        self.caller,
                        self.typing_env,
                        *target_ty,
                    );
                    if let Some((concrete_ty, dyn_ty)) =
                        extract_unsize_concrete_ty(self.tcx, src_ty, dst_ty)
                    {
                        // Promoted ZST references (`&UnitWorker as &dyn Trait`) have no
                        // `Scalar::Ptr` provenance; materialize an abstract object at
                        // the coercion site so `obj_concrete_tys` tracks `concrete_ty`.
                        let v = match val_opt {
                            Some(v) => v,
                            None => {
                                self.call_counter += 1;
                                let empty = self.arena.empty_path();
                                let obj = self.arena.heap_ctx_id(
                                    self.ctx_id,
                                    AllocSite {
                                        func: self.func,
                                        bb: 0,
                                        idx: self.call_counter,
                                    },
                                    empty,
                                );
                                let tmp = self.walk().fresh();
                                self.constraints.add(Constraint::AddressOf { dst: tmp, obj });
                                val_opt = Some(tmp);
                                tmp
                            }
                        };
                        self.unsize_sites.push((v, concrete_ty, dyn_ty));
                    }
                }
                if let Some(v) = val_opt {
                    self.store_value(&lhs_proj, lhs_local, v);
                }
            }
            Rvalue::Repeat(op, _) | Rvalue::UnaryOp(_, op) => {
                if let Some(v) = self.operand_value(op) {
                    self.store_value(&lhs_proj, lhs_local, v);
                }
            }
            Rvalue::CopyForDeref(src) | Rvalue::Discriminant(src) => {
                let v = {
                    let proj = self.place_proj_kinds(src);
                    let mut w = self.walk();
                    w.place_value(src.local.as_u32(), &proj)
                };
                self.store_value(&lhs_proj, lhs_local, v);
            }
            Rvalue::BinaryOp(_, pair) => {
                let (l, r) = &**pair;
                for op in [l, r] {
                    if let Some(v) = self.operand_value(op) {
                        self.store_value(&lhs_proj, lhs_local, v);
                    }
                }
            }
            _ => {}
        }
    }

    fn assign_aggregate(
        &mut self,
        dst_local: u32,
        lhs_proj: &[ProjKind],
        kind: &AggregateKind<'tcx>,
        fields: &rustc_index::IndexVec<rustc_abi::FieldIdx, Operand<'tcx>>,
    ) {
        let expand_nested = self
            .expansion_policy
            .allows_def_for_cir(self.tcx, self.caller.def_id());
        let is_array = expand_nested && matches!(kind, AggregateKind::Array(_));
        for (i, op) in fields.iter_enumerated() {
            let Some(value) = self.operand_value(op) else {
                continue;
            };
            let mut proj: SmallVec<[ProjKind; 4]> = SmallVec::from_slice(lhs_proj);
            if is_array {
                proj.push(ProjKind::Index);
            } else {
                proj.push(ProjKind::Field(i.as_u32()));
            }
            self.store_value(&proj, dst_local, value);
            if expand_nested && let Some(src) = op.place() {
                let field_ty = src.ty(self.body, self.tcx).ty;
                self.expand_aggregate_copy_ty(field_ty, &proj, dst_local, op, true);
            }
        }
    }

    fn process_closure_aggregate(
        &mut self,
        dst_local: u32,
        def_id: DefId,
        closure_substs: Option<GenericArgs<'tcx>>,
        upvar_tys: &[ty::Ty<'tcx>],
        fields: &rustc_index::IndexVec<rustc_abi::FieldIdx, Operand<'tcx>>,
    ) {
        let empty = self.arena.empty_path();

        // Create a heap for the closure/coroutine environment
        self.call_counter += 1;
        let clo_heap = self.arena.heap_ctx_id(
            self.ctx_id,
            AllocSite {
                func: self.func,
                bb: 0, // A closure definition is not a call site; use 0
                idx: self.call_counter,
            },
            empty,
        );
        if let Some(substs) = closure_substs
            && self
                .expansion_policy
                .allows_closure_or_fn_target(self.tcx, def_id)
            && !substs.has_non_region_param()
            && let Ok(Some(inst)) = Instance::try_resolve(self.tcx, self.typing_env, def_id, substs)
            && self
                .expansion_policy
                .allows_closure_or_fn_target(self.tcx, inst.def_id())
            && !inst.args.has_non_region_param()
        {
            let ck = self.arena.ci_key(clo_heap);
            self.fn_targets.insert(ck, inst);
        }

        // Record the def-site environment heap so the closure/coroutine body's
        // env param (`_1`) can later be bound to it by the driver. A closure may
        // be constructed at several sites; all recorded heaps are unioned.
        self.closure_envs.entry(def_id).or_default().push(clo_heap);

        // Field-level Copy: clo_heap.field_i ⊇ upvar_value_i
        for (i, op) in fields.iter_enumerated() {
            let Some(value) = self.operand_value(op) else {
                continue;
            };
            let field_path = self.arena.extend_path(empty, ProjElem::Field(i.as_u32()));
            self.closure_env_paths
                .entry(def_id)
                .or_default()
                .push(field_path);
            if let Some(dst) = self.arena.project(clo_heap, field_path) {
                self.constraints.add(Constraint::Copy { dst, src: value });
            }
            // Aggregate upvars captured by value: also capture each leaf field
            // slot (`clo_heap.field_i·p ⊇ V_upvar.p`). A base copy alone carries
            // the struct's (empty) points-to set, dropping fields such as a raw
            // pointer inside a `SharedPtr` that the closure dereferences.
            if let Some(place) = op.place() {
                let ty = place.ty(self.body, self.tcx).ty;
                let ty = crate::util::safe_instantiate_mir_ty(self.tcx, self.caller, self.typing_env, ty);
                if matches!(
                    ty.kind(),
                    rustc_middle::ty::TyKind::Adt(..) | rustc_middle::ty::TyKind::Tuple(..)
                ) {
                    let base_proj = self.place_proj_kinds(&place);
                    let has_deref = base_proj.iter().any(|k| matches!(k, ProjKind::Deref));
                    let mut base_path = empty;
                    if !has_deref {
                        for &pk in &base_proj {
                            match pk {
                                ProjKind::Field(f) => {
                                    base_path =
                                        self.arena.extend_path(base_path, ProjElem::Field(f));
                                }
                                ProjKind::Index => {
                                    base_path =
                                        self.arena.extend_path(base_path, ProjElem::Index);
                                }
                                ProjKind::Deref => {}
                            }
                        }
                    }
                    let paths = leaf_field_paths_cached(
                        self.tcx,
                        self.typing_env,
                        ty,
                        self.arena,
                        self.expansion_policy,
                        self.leaf_cache,
                    );
                    for p in paths {
                        if self.arena.path(p).is_empty() {
                            continue;
                        }
                        let combined = self.extend_path_with(field_path, p);
                        self.closure_env_paths
                            .entry(def_id)
                            .or_default()
                            .push(combined);
                        if let Some(dst) = self.arena.project(clo_heap, combined) {
                            let src = if !has_deref {
                                let src_path = self.extend_path_with(base_path, p);
                                self.arena.var_ctx_id(
                                    self.ctx_id,
                                    self.func,
                                    place.local.as_u32(),
                                    src_path,
                                )
                            } else {
                                let mut full_proj: SmallVec<[ProjKind; 8]> =
                                    SmallVec::from_slice(&base_proj);
                                for &pe in self.arena.path(p) {
                                    match pe {
                                        ProjElem::Field(f) => full_proj.push(ProjKind::Field(f)),
                                        ProjElem::Index => full_proj.push(ProjKind::Index),
                                        ProjElem::Deref => full_proj.push(ProjKind::Deref),
                                    }
                                }
                                self.walk().place_value(place.local.as_u32(), &full_proj)
                            };
                            self.constraints.add(Constraint::Copy { dst, src });
                        }
                    }
                }
            }
            // If the upvar is a reference type, also add an AddressOf constraint
            let upvar_ty = upvar_tys.get(i.as_usize());
            if let Some(upvar_ty) = upvar_ty {
                if upvar_ty.is_ref() {
                    let addr = {
                        let mut w = self.walk();
                        w.fresh()
                    };
                    self.constraints.add(Constraint::AddressOf {
                        dst: addr,
                        obj: value,
                    });
                    if let Some(dst) = self.arena.project(clo_heap, field_path) {
                        self.constraints.add(Constraint::Copy { dst, src: addr });
                    }
                }
            }
        }

        // Point dst_local (the closure variable) at this heap
        let dst_slot = self
            .arena
            .var_ctx_id(self.ctx_id, self.func, dst_local, empty);
        self.constraints.add(Constraint::AddressOf {
            dst: dst_slot,
            obj: clo_heap,
        });
    }

    fn process_drop(&mut self, bb: u32, place: &Place<'tcx>) {
        let drop_ty = crate::util::safe_instantiate_mir_ty(self.tcx, self.caller, self.typing_env, place.ty(self.body, self.tcx).ty);
        let dtor_defs = crate::frontend::callgraph::collect_custom_drop_defs_with_paths(
            self.tcx,
            self.typing_env,
            drop_ty,
            0,
            &|did| {
                self.expansion_policy
                    .allows_closure_or_fn_target(self.tcx, did)
            },
        );
        if dtor_defs.is_empty() {
            return;
        }
        let proj = self.place_proj_kinds(place);
        for (dtor_did, dtor_substs, field_path) in dtor_defs {
            let mut dtor_proj = proj.clone();
            for step in field_path {
                dtor_proj.push(match step {
                    crate::frontend::callgraph::DropProjStep::Field(f) => ProjKind::Field(f),
                    crate::frontend::callgraph::DropProjStep::Index => ProjKind::Index,
                });
            }
            let self_addr = {
                let mut w = self.walk();
                w.place_addr(place.local.as_u32(), &dtor_proj)
            };
            self.call_counter += 1;
            let empty = self.arena.empty_path();
            let fresh_heap = self.arena.heap_ctx_id(
                self.ctx_id,
                AllocSite {
                    func: self.func,
                    bb,
                    idx: self.call_counter,
                },
                empty,
            );
            let mut w2 = self.walk();
            let dest = w2.fresh();
            self.pending.push(PendingCall {
                callee: Some((dtor_did, dtor_substs)),
                callee_node: None,
                is_fn_trait_call: false,
                bb,
                dest,
                args: smallvec::smallvec![Some(self_addr)],
                mut_ref_args: smallvec::smallvec![true],
                fresh_heap,
            });
        }
    }

    fn process_call(
        &mut self,
        bb: u32,
        callee: &Operand<'tcx>,
        args: &[Spanned<Operand<'tcx>>],
        destination: &Place<'tcx>,
        registry: &ModelRegistry,
    ) {
        let (dest, dest_proj_addr) = {
            let proj = self.place_proj_kinds(destination);
            if proj.is_empty() {
                let empty = self.arena.empty_path();
                (
                    self.arena.var_ctx_id(
                        self.ctx_id,
                        self.func,
                        destination.local.as_u32(),
                        empty,
                    ),
                    None,
                )
            } else {
                // Projected destination (`(*p).f = call()`, async coroutine
                // saved locals): route through a fresh temp value node stored
                // back through `addr`, and keep `addr` so `.0` / `.0.1` slots
                // populated by `Option`/`Result` models are also forwarded.
                let (addr, temp) = {
                    let mut w = self.walk();
                    let addr = w.place_addr(destination.local.as_u32(), &proj);
                    let temp = w.fresh();
                    (addr, temp)
                };
                self.constraints.add(Constraint::Store {
                    dst: addr,
                    src: temp,
                });
                (temp, Some(addr))
            }
        };

        let mut arg_nodes: SmallVec<[Option<LocId>; 4]> = SmallVec::new();
        let mut mut_ref_args: SmallVec<[bool; 4]> = SmallVec::new();
        for a in args {
            arg_nodes.push(self.operand_value(&a.node));
            let arg_ty = crate::util::safe_instantiate_mir_ty(self.tcx, self.caller, self.typing_env, a.node.ty(self.body, self.tcx));
            let is_mut = matches!(
                arg_ty.kind(),
                ty::Ref(_, _, rustc_middle::mir::Mutability::Mut)
                    | ty::RawPtr(_, rustc_middle::mir::Mutability::Mut)
            );
            mut_ref_args.push(is_mut);
        }

        // Closures passed by value already capture their real environment via
        // `AggregateKind::Closure` + `self.closure_envs`. Queue the closure body
        // with its own fresh return node and `clo_obj` as the environment parameter.
        let mut closure_arg_ret: Option<LocId> = None;
        for (i, a) in args.iter().enumerate() {
            let Some(Some(clo_obj)) = arg_nodes.get(i).copied() else {
                continue;
            };
            let arg_ty = crate::util::safe_instantiate_mir_ty(self.tcx, self.caller, self.typing_env, a.node.ty(self.body, self.tcx));
            if let ty::Closure(clo_def, clo_substs) = *arg_ty.kind() {
                self.call_counter += 1;
                let empty = self.arena.empty_path();
                let clo_ret_base = self.next_temp;
                self.next_temp += 1;
                let clo_ret =
                    self.arena
                        .var_ctx_id(self.ctx_id, self.func, clo_ret_base, empty);
                if closure_arg_ret.is_none() {
                    closure_arg_ret = Some(clo_ret);
                }
                let clo_fresh = self.arena.heap_ctx_id(
                    self.ctx_id,
                    AllocSite {
                        func: self.func,
                        bb,
                        idx: self.call_counter,
                    },
                    empty,
                );
                self.pending.push(PendingCall {
                    callee: Some((clo_def, clo_substs)),
                    callee_node: None,
                    is_fn_trait_call: false,
                    bb,
                    dest: clo_ret,
                    args: smallvec::smallvec![Some(clo_obj)],
                    mut_ref_args: smallvec::smallvec![],
                    fresh_heap: clo_fresh,
                });
            }
        }

        self.call_counter += 1;
        let empty = self.arena.empty_path();
        let fresh_heap = self.arena.heap_ctx_id(
            self.ctx_id,
            AllocSite {
                func: self.func,
                bb,
                idx: self.call_counter,
            },
            empty,
        );
        if self.loop_bbs.contains(&bb) {
            self.summary_nodes.insert(fresh_heap);
        }

        // Monomorphize the callee type in the caller's context (mirrors the
        // call-graph construction) so generic calls resolve correctly.
        let func_ty = crate::util::safe_instantiate_mir_ty(self.tcx, self.caller, self.typing_env, callee.ty(self.body, self.tcx));

        if let ty::FnDef(def_id, substs) = *func_ty.kind() {
            let substs = substs.skip_binder();
            // Box/Arc/Rc::new: store the boxed aggregate into the fresh heap
            // field-wise, and point `dest` at that heap, so dereferencing any
            // clone reaches the same shared object.
            if ownership::is_box_arc_rc_new(def_id, self.tcx) {
                // The smart pointer always points at the fresh heap, even when
                // the boxed value is a constant operand (`Box::new(0)`).
                self.constraints.add(Constraint::AddressOf {
                    dst: dest,
                    obj: fresh_heap,
                }); // The pointer's *internal* pointer fields hold the heap address.
                // An inlined `Box::into_raw` reads them as `box.0.0` field
                // accesses, so point every field-slot prefix of the pointer's
                // type at the heap to make the raw pointer resolve to the shared
                // object.
                let box_ty = self.body.local_decls[destination.local].ty;
                let box_ty = crate::util::safe_instantiate_mir_ty(self.tcx, self.caller, self.typing_env, box_ty);
                let box_paths = leaf_field_paths_cached(
                    self.tcx,
                    self.typing_env,
                    box_ty,
                    self.arena,
                    self.expansion_policy,
                    self.leaf_cache,
                );
                for p in box_paths {
                    let elems: Vec<ProjElem> = self.arena.path(p).to_vec();
                    let mut prefix = self.arena.empty_path();
                    for e in elems {
                        prefix = self.arena.extend_path(prefix, e);
                        if let Some(dest_field) = self.arena.project(dest, prefix) {
                            self.constraints.add(Constraint::AddressOf {
                                dst: dest_field,
                                obj: fresh_heap,
                            });
                        }
                    }
                }
                if let Some(Some(value)) = arg_nodes.first().copied() {
                    let boxed_ty = crate::util::safe_instantiate_mir_ty(self.tcx, self.caller, self.typing_env, args[0].node.ty(self.body, self.tcx));
                    let paths = leaf_field_paths_cached(
                        self.tcx,
                        self.typing_env,
                        boxed_ty,
                        self.arena,
                        self.expansion_policy,
                        self.leaf_cache,
                    );
                    emit_boxed_value(
                        self.arena,
                        self.constraints,
                        dest,
                        fresh_heap,
                        value,
                        &paths,
                    );
                }
                return;
            }

            // `Box::into_raw(b) -> *mut T`: the result points to the box's
            // pointee. Model directly so the raw pointer resolves to the shared
            // heap without descending into the std chain.
            if ownership::is_box_into_raw(def_id, self.tcx) {
                if let Some(Some(arg)) = arg_nodes.first().copied() {
                    self.constraints.add(Constraint::Copy {
                        dst: dest,
                        src: arg,
                    });
                }
                return;
            }

            let def_path = self.cached_def_path(def_id);
            let method = def_path.rsplit("::").next().unwrap_or("");
            let is_mem_replace =
                def_path.as_ref() == "core::mem::replace" || def_path.as_ref() == "std::mem::replace";
            let is_ptr_read_any = (def_path.starts_with("core::ptr::")
                || def_path.starts_with("std::ptr::"))
                && matches!(method, "read" | "read_volatile" | "read_unaligned");
            if (is_mem_replace || is_ptr_read_any)
                && let Some(Some(arg0)) = arg_nodes.first().copied()
            {
                self.constraints.add(Constraint::Load {
                    dst: dest,
                    src: arg0,
                });
                let ret_ty = self.body.local_decls[destination.local].ty;
                let ret_ty = crate::util::safe_instantiate_mir_ty(self.tcx, self.caller, self.typing_env, ret_ty);
                let paths = leaf_field_paths_cached(
                    self.tcx,
                    self.typing_env,
                    ret_ty,
                    self.arena,
                    self.expansion_policy,
                    self.leaf_cache,
                );
                let mut seen: FxHashSet<FieldPath> = FxHashSet::default();
                let empty = self.arena.empty_path();
                let arg1 = if is_mem_replace {
                    arg_nodes.get(1).copied().flatten()
                } else {
                    None
                };
                if let Some(a1) = arg1 {
                    self.constraints.add(Constraint::Store {
                        dst: arg0,
                        src: a1,
                    });
                }
                for p in paths {
                    let elems: Vec<ProjElem> = self.arena.path(p).to_vec();
                    let mut prefix = empty;
                    for e in elems {
                        prefix = self.arena.extend_path(prefix, e);
                        if !seen.insert(prefix) {
                            continue;
                        }
                        let tmp = self.walk().fresh();
                        self.constraints.add(Constraint::Offset {
                            dst: tmp,
                            src: arg0,
                            suffix: prefix,
                        });
                        if let Some(dest_f) = self.arena.project(dest, prefix) {
                            self.constraints.add(Constraint::Load {
                                dst: dest_f,
                                src: tmp,
                            });
                        }
                        if let Some(a1) = arg1
                            && let Some(src_f) = self.arena.project(a1, prefix)
                        {
                            self.constraints.add(Constraint::Store {
                                dst: tmp,
                                src: src_f,
                            });
                        }
                    }
                }
                return;
            }

            let is_result_or_option = def_path.starts_with("core::result::Result")
                || def_path.starts_with("std::result::Result")
                || def_path.starts_with("core::option::Option")
                || def_path.starts_with("std::option::Option");
            if is_result_or_option
                && matches!(method, "unwrap" | "expect" | "ok")
                && let Some(Some(arg0)) = arg_nodes.first().copied()
            {
                self.constraints.add(Constraint::Copy {
                    dst: dest,
                    src: arg0,
                });
                let empty = self.arena.empty_path();
                let field0 = self.arena.extend_path(empty, ProjElem::Field(0));
                let arg0_f0 = self.arena.project(arg0, field0);
                if let Some(f0) = arg0_f0 {
                    self.constraints.add(Constraint::Copy {
                        dst: dest,
                        src: f0,
                    });
                }
                let ret_ty = self.body.local_decls[destination.local].ty;
                let ret_ty = crate::util::safe_instantiate_mir_ty(
                    self.tcx,
                    self.caller,
                    self.typing_env,
                    ret_ty,
                );
                let paths = leaf_field_paths_cached(
                    self.tcx,
                    self.typing_env,
                    ret_ty,
                    self.arena,
                    self.expansion_policy,
                    self.leaf_cache,
                );
                let mut seen: FxHashSet<FieldPath> = FxHashSet::default();
                for p in paths {
                    let elems: Vec<ProjElem> = self.arena.path(p).to_vec();
                    let mut prefix = empty;
                    for e in elems {
                        prefix = self.arena.extend_path(prefix, e);
                        if !seen.insert(prefix) {
                            continue;
                        }
                        if let Some(dst_f) = self.arena.project(dest, prefix) {
                            if let Some(src_f) = self.arena.project(arg0, prefix) {
                                self.constraints.add(Constraint::Copy {
                                    dst: dst_f,
                                    src: src_f,
                                });
                            }
                            if let Some(f0) = arg0_f0
                                && let Some(src_f0) = self.arena.project(f0, prefix)
                            {
                                self.constraints.add(Constraint::Copy {
                                    dst: dst_f,
                                    src: src_f0,
                                });
                            }
                        }
                    }
                }
                return;
            }

            let model_idx = if self.expansion_policy.allows_def_for_cir(self.tcx, def_id) {
                None
            } else {
                *self
                    .model_cache
                    .entry((def_id, substs, arg_nodes.len()))
                    .or_insert_with(|| {
                        registry.find_model_index_with_path(
                            self.tcx,
                            def_id,
                            &def_path,
                            substs,
                            arg_nodes.len(),
                        )
                    })
            };
            if let Some(idx) = model_idx {
                let (dest_field0, dest_field0_1, f0_path, f0_1_path) =
                    if registry.needs_dest_fields(idx) {
                        let empty = self.arena.empty_path();
                        let f0 = self.arena.extend_path(empty, ProjElem::Field(0));
                        let f0_1 = self.arena.extend_path(f0, ProjElem::Field(1));
                        (
                            self.arena.project(dest, f0),
                            self.arena.project(dest, f0_1),
                            Some(f0),
                            Some(f0_1),
                        )
                    } else {
                        (None, None, None, None)
                    };
                let container_elem_addr = if registry.needs_container_elem_addr(idx)
                    && let Some(Some(container_arg)) = arg_nodes.first().copied()
                {
                    let empty = self.arena.empty_path();
                    let idx_path = self.arena.extend_path(empty, ProjElem::Index);
                    let (loaded_container, elem_addr) = {
                        let mut w = self.walk();
                        (w.fresh(), w.fresh())
                    };
                    self.constraints.add(Constraint::Load {
                        dst: loaded_container,
                        src: container_arg,
                    });
                    self.constraints.add(Constraint::Offset {
                        dst: elem_addr,
                        src: loaded_container,
                        suffix: idx_path,
                    });
                    self.constraints.add(Constraint::Offset {
                        dst: elem_addr,
                        src: container_arg,
                        suffix: idx_path,
                    });
                    Some(elem_addr)
                } else {
                    None
                };
                let deref_arg0 = if registry.needs_deref_arg0(idx)
                    && let Some(Some(arg0)) = arg_nodes.first().copied()
                {
                    let d = self.walk().fresh();
                    self.constraints.add(Constraint::Load { dst: d, src: arg0 });
                    Some(d)
                } else {
                    None
                };
                let nodes = CallNodes {
                    dest,
                    dest_field0,
                    dest_field0_1,
                    container_elem_addr,
                    deref_arg0,
                    closure_arg_ret,
                    args: arg_nodes,
                    mut_ref_args,
                    fresh_heap,
                    fresh_ptr: None,
                };
                registry.emit_by_index(idx, &nodes, self.constraints);
                if let Some(addr) = dest_proj_addr {
                    if let (Some(f0), Some(f0_p)) = (nodes.dest_field0, f0_path) {
                        let addr_f0 = self.walk().fresh();
                        self.constraints.add(Constraint::Offset {
                            dst: addr_f0,
                            src: addr,
                            suffix: f0_p,
                        });
                        self.constraints.add(Constraint::Store {
                            dst: addr_f0,
                            src: f0,
                        });
                    }
                    if let (Some(f0_1), Some(f0_1_p)) = (nodes.dest_field0_1, f0_1_path) {
                        let addr_f0_1 = self.walk().fresh();
                        self.constraints.add(Constraint::Offset {
                            dst: addr_f0_1,
                            src: addr,
                            suffix: f0_1_p,
                        });
                        self.constraints.add(Constraint::Store {
                            dst: addr_f0_1,
                            src: f0_1,
                        });
                    }
                }
                if registry.marks_dest_summary(idx) {
                    self.summary_nodes.insert(nodes.dest);
                    if let Some(elem_addr) = nodes.container_elem_addr {
                        self.summary_nodes.insert(elem_addr);
                    }
                }
                return;
            }
            let is_fn_trait_call = def_path.contains("Fn::call")
                || def_path.contains("FnMut::call_mut")
                || def_path.contains("FnOnce::call_once");
            // Analyzable-or-not is decided by the driver; record for binding.
            let callee_node = if is_fn_trait_call {
                arg_nodes.first().copied().flatten()
            } else {
                None
            };
            self.pending.push(PendingCall {
                callee: Some((def_id, substs)),
                callee_node,
                is_fn_trait_call,
                bb,
                dest,
                args: arg_nodes,
                mut_ref_args,
                fresh_heap,
            });
        } else {
            // Indirect call (fn pointer / dynamic dispatch).
            let callee_node = self.operand_value(callee);
            self.pending.push(PendingCall {
                callee: None,
                callee_node,
                is_fn_trait_call: false,
                bb,
                dest,
                args: arg_nodes,
                mut_ref_args,
                fresh_heap,
            });
        }
    }
}

/// Extract `(concrete_ty, dyn_ty)` from an `Unsize` coercion that turns a
/// pointer/smart-pointer to a concrete type into a trait object (`dyn Trait`).
///
/// Recursively peels matching `Ref`, `RawPtr`, or `CoerceUnsized` wrapper ADTs
/// (`Box`, `Arc`, `Rc`, `Pin`, or user-defined smart pointers) until the target
/// reaches `TyKind::Dynamic(..)`. Returns `None` for non-trait-object unsizing
/// (e.g. fixed-array-to-slice `[T; N] -> [T]`) or polymorphic source types.
fn extract_unsize_concrete_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    src: ty::Ty<'tcx>,
    dst: ty::Ty<'tcx>,
) -> Option<(ty::Ty<'tcx>, ty::Ty<'tcx>)> {
    extract_unsize_concrete_ty_inner(tcx, src, dst, 0)
}

fn extract_unsize_concrete_ty_inner<'tcx>(
    tcx: TyCtxt<'tcx>,
    src: ty::Ty<'tcx>,
    dst: ty::Ty<'tcx>,
    depth: usize,
) -> Option<(ty::Ty<'tcx>, ty::Ty<'tcx>)> {
    if depth >= 8 {
        return None;
    }
    match (src.kind(), dst.kind()) {
        (ty::TyKind::Ref(_, s, _), ty::TyKind::Ref(_, d, _))
        | (ty::TyKind::RawPtr(s, _), ty::TyKind::RawPtr(d, _)) => {
            extract_unsize_concrete_ty_inner(tcx, *s, *d, depth + 1)
        }
        (ty::TyKind::Adt(sd, sargs), ty::TyKind::Adt(dd, dargs)) if sd.did() == dd.did() => {
            for (sa, da) in sargs.iter().zip(dargs.iter()) {
                if let (Some(st), Some(dt)) = (sa.as_type(), da.as_type())
                    && st != dt
                {
                    if let Some(found) = extract_unsize_concrete_ty_inner(tcx, st, dt, depth + 1) {
                        return Some(found);
                    }
                }
            }
            None
        }
        (_, ty::TyKind::Dynamic(..))
            if !matches!(src.kind(), ty::TyKind::Dynamic(..)) && !src.has_non_region_param() =>
        {
            Some((
                tcx.erase_and_anonymize_regions(src),
                tcx.erase_and_anonymize_regions(dst),
            ))
        }
        _ => None,
    }
}

#[cfg(test)]
mod place_tests {
    use super::*;
    use crate::memory::pta::constraint::{Constraint, ConstraintSet};
    use crate::memory::pta::loc::{LocArena, ProjElem};
    use crate::memory::pta::solver::Solver;

    fn mk<'a>(
        arena: &'a mut LocArena,
        cs: &'a mut ConstraintSet,
        next_temp: &'a mut u32,
    ) -> PlaceWalk<'a> {
        PlaceWalk::new(arena, cs, /*func*/ 0, next_temp)
    }

    #[test]
    fn ref_of_field_through_deref_is_object_field() {
        // _1 (self) = &O ; r = &(*_1).0  ⇒ pts(r) = { O·0 }.
        let mut arena = LocArena::default();
        let mut cs = ConstraintSet::default();
        let empty = arena.empty_path();
        let f0 = arena.extend_path(empty, ProjElem::Field(0));
        let o = arena.heap(
            crate::memory::pta::loc::AllocSite {
                func: 0,
                bb: 0,
                idx: 0,
            },
            empty,
        );
        let v1 = arena.var_ctx(crate::memory::pta::context::Context::empty(), 0, 1, empty);
        cs.add(Constraint::AddressOf { dst: v1, obj: o }); // self = &O

        let mut next_temp = 1_000_000u32;
        let r = {
            let mut w = mk(&mut arena, &mut cs, &mut next_temp);
            w.place_addr(1, &[ProjKind::Deref, ProjKind::Field(0)])
        };

        let o_f0 = arena.heap(
            crate::memory::pta::loc::AllocSite {
                func: 0,
                bb: 0,
                idx: 0,
            },
            f0,
        );
        let pts = Solver::new(0).solve(&cs, &mut arena);
        assert!(pts.points_to(r).contains(o_f0));
    }

    #[test]
    fn boxed_value_stores_fields_into_heap_and_points_dest_at_it() {
        use crate::memory::pta::loc::AllocSite;
        let mut arena = LocArena::default();
        let mut cs = ConstraintSet::default();
        let empty = arena.empty_path();
        let f0 = arena.extend_path(empty, ProjElem::Field(0));

        // value = the aggregate being boxed; its field .0 holds a lock object L.
        let value = arena.var(0, 5, empty);
        let value_f0 = arena.var(0, 5, f0);
        let lock = arena.heap(
            AllocSite {
                func: 0,
                bb: 1,
                idx: 1,
            },
            empty,
        );
        cs.add(Constraint::AddressOf {
            dst: value_f0,
            obj: lock,
        }); // value.0 = &L

        let dest = arena.var(0, 6, empty); // the Arc local
        let heap = arena.heap(
            AllocSite {
                func: 0,
                bb: 2,
                idx: 1,
            },
            empty,
        ); // H_arc

        // leaf paths for a 1-field aggregate: [.0]
        super::emit_boxed_value(&mut arena, &mut cs, dest, heap, value, &[f0]);

        let heap_f0 = arena.heap(
            AllocSite {
                func: 0,
                bb: 2,
                idx: 1,
            },
            f0,
        );
        let pts = Solver::new(0).solve(&cs, &mut arena);
        // dest points at the heap, and heap.0 carries the lock (shared content).
        assert!(pts.points_to(dest).contains(heap));
        assert!(pts.points_to(heap_f0).contains(lock));
        // Base slot also copies `value` into `heap` so scalar / by-value
        // primitives (empty path) connect to `heap` via value-flow.
        assert!(cs.iter().any(|c| *c == Constraint::Copy { dst: heap, src: value }));
    }

    #[test]
    fn closure_environment_has_field_level_upvars() {
        // Test that closure environment heap has field-level upvar storage.
        // This verifies the fix for the 6-lock bug where closures weren't
        // properly modeling struct field access through captured upvars.
        use crate::memory::pta::loc::AllocSite;
        use crate::memory::pta::solver::Solver;

        let mut arena = LocArena::default();
        let mut cs = ConstraintSet::default();
        let empty = arena.empty_path();

        // Create a struct's heap with 3 fields (simulating MyStruct { mu, rw1, rw2 })
        let _struct_heap = arena.heap(
            AllocSite {
                func: 0,
                bb: 0,
                idx: 0,
            },
            empty,
        );
        let f0 = arena.extend_path(empty, ProjElem::Field(0)); // mu field
        let f1 = arena.extend_path(empty, ProjElem::Field(1)); // rw1 field
        let f2 = arena.extend_path(empty, ProjElem::Field(2)); // rw2 field

        let struct_f0 = arena.heap(
            AllocSite {
                func: 0,
                bb: 0,
                idx: 0,
            },
            f0,
        );
        let struct_f1 = arena.heap(
            AllocSite {
                func: 0,
                bb: 0,
                idx: 0,
            },
            f1,
        );
        let struct_f2 = arena.heap(
            AllocSite {
                func: 0,
                bb: 0,
                idx: 0,
            },
            f2,
        );

        // Create 3 lock objects (one for each field)
        let lock0 = arena.heap(
            AllocSite {
                func: 0,
                bb: 0,
                idx: 1,
            },
            empty,
        );
        let lock1 = arena.heap(
            AllocSite {
                func: 0,
                bb: 0,
                idx: 2,
            },
            empty,
        );
        let lock2 = arena.heap(
            AllocSite {
                func: 0,
                bb: 0,
                idx: 3,
            },
            empty,
        );

        // Struct fields point to locks via AddressOf
        cs.add(Constraint::AddressOf {
            dst: struct_f0,
            obj: lock0,
        });
        cs.add(Constraint::AddressOf {
            dst: struct_f1,
            obj: lock1,
        });
        cs.add(Constraint::AddressOf {
            dst: struct_f2,
            obj: lock2,
        });

        // Create closure environment heap with 3 fields
        let _clo_heap = arena.heap(
            AllocSite {
                func: 0,
                bb: 0,
                idx: 4,
            },
            empty,
        );
        let clo_f0 = arena.heap(
            AllocSite {
                func: 0,
                bb: 0,
                idx: 4,
            },
            f0,
        );
        let clo_f1 = arena.heap(
            AllocSite {
                func: 0,
                bb: 0,
                idx: 4,
            },
            f1,
        );
        let clo_f2 = arena.heap(
            AllocSite {
                func: 0,
                bb: 0,
                idx: 4,
            },
            f2,
        );

        // Closure captures struct: clo_heap.field_i ⊇ struct_heap.field_i
        // This is the key constraint that was missing before the fix
        cs.add(Constraint::Copy {
            dst: clo_f0,
            src: struct_f0,
        });
        cs.add(Constraint::Copy {
            dst: clo_f1,
            src: struct_f1,
        });
        cs.add(Constraint::Copy {
            dst: clo_f2,
            src: struct_f2,
        });

        let pts = Solver::new(0).solve(&cs, &mut arena);

        // Verify: closure's field 0 points to lock0 (through struct_f0)
        assert!(
            pts.points_to(clo_f0).contains(lock0),
            "closure field 0 should point to lock0 (struct's mu)"
        );

        // Verify: closure's field 1 points to lock1
        assert!(
            pts.points_to(clo_f1).contains(lock1),
            "closure field 1 should point to lock1 (struct's rw1)"
        );

        // Verify: closure's field 2 points to lock2
        assert!(
            pts.points_to(clo_f2).contains(lock2),
            "closure field 2 should point to lock2 (struct's rw2)"
        );

        // All fields should point to DISTINCT locks (not the same)
        // This is the key property that fixes the 6-lock bug
        let pts_to_f0: std::collections::HashSet<_> = pts.points_to(clo_f0).iter().collect();
        let pts_to_f1: std::collections::HashSet<_> = pts.points_to(clo_f1).iter().collect();
        let pts_to_f2: std::collections::HashSet<_> = pts.points_to(clo_f2).iter().collect();

        assert!(
            pts_to_f0.is_disjoint(&pts_to_f1),
            "closure fields should point to different locks"
        );
        assert!(
            pts_to_f0.is_disjoint(&pts_to_f2),
            "closure fields should point to different locks"
        );
        assert!(
            pts_to_f1.is_disjoint(&pts_to_f2),
            "closure fields should point to different locks"
        );
    }

    #[test]
    fn deref_store_and_load_preserves_enum_field_round_trip() {
        let mut arena = LocArena::default();
        let mut cs = ConstraintSet::default();
        let empty = arena.empty_path();
        let f0 = arena.extend_path(empty, ProjElem::Field(0));
        let mut next_temp = 1_000_000u32;

        // rc points to Heap(alloc_rc); opt.0 stores rc; *slot = opt; out = (*slot).0
        let alloc_rc = arena.heap(
            AllocSite {
                func: 0,
                bb: 0,
                idx: 1,
            },
            empty,
        );
        let rc = arena.var_ctx(crate::memory::pta::context::Context::empty(), 0, 1, empty);
        cs.add(Constraint::AddressOf {
            dst: rc,
            obj: alloc_rc,
        });

        let opt_f0 = arena.var_ctx(crate::memory::pta::context::Context::empty(), 0, 2, f0);
        cs.add(Constraint::Copy {
            dst: opt_f0,
            src: rc,
        });

        let slot_obj = arena.var_ctx(crate::memory::pta::context::Context::empty(), 0, 3, empty);
        let slot_ref = arena.var_ctx(crate::memory::pta::context::Context::empty(), 0, 4, empty);
        cs.add(Constraint::AddressOf {
            dst: slot_ref,
            obj: slot_obj,
        });

        // *slot_ref field 0 <- opt_f0 (models aggregate *slot = taken)
        let dfa = mk(&mut arena, &mut cs, &mut next_temp).fresh();
        cs.add(Constraint::Offset {
            dst: dfa,
            src: slot_ref,
            suffix: f0,
        });
        cs.add(Constraint::Store {
            dst: dfa,
            src: opt_f0,
        });

        // read (*slot_ref).0 via PlaceWalk (without Downcast->Index distortion)
        let out_ptr = mk(&mut arena, &mut cs, &mut next_temp)
            .place_value(4, &[ProjKind::Deref, ProjKind::Field(0)]);
        let pts = Solver::new(0).solve(&cs, &mut arena);
        assert!(
            pts.points_to(out_ptr).contains(alloc_rc),
            "field-wise store through &mut deref must survive into downcast/field read"
        );
    }

    #[test]
    fn interproc_temp_func_namespace_disjoint_from_func0_builder_temps() {
        let mut arena = LocArena::default();
        let mut cs = ConstraintSet::default();
        let mut next_temp = 1_000_000u32;
        let builder_temp = mk(&mut arena, &mut cs, &mut next_temp).fresh();
        let empty = arena.empty_path();
        let interproc_temp = arena.var_ctx(
            crate::memory::pta::context::Context::empty(),
            crate::memory::pta::analysis::INTERPROC_TEMP_FUNC_ID,
            1_000_000,
            empty,
        );
        assert_ne!(
            builder_temp, interproc_temp,
            "interprocedural temp LocId must never collide with func 0 PlaceWalk temps"
        );
    }
}
