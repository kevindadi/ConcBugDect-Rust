//! Whole-program driver.
//!
//! [`PointerAnalysis`] builds constraints for all functions reachable (by
//! direct calls) from a set of roots, performing interprocedural binding for
//! analyzable callees and falling back to the conservative model otherwise,
//! then solves to a [`PointsToResult`]. Call-site sensitivity (k-CFA) is
//! controlled by `k`: each `(instance, context)` pair is built once and its
//! local/place nodes are tagged with that context. `k = 0` reduces to a single
//! context-insensitive context.

extern crate rustc_middle;

use std::collections::VecDeque;
use std::rc::Rc;

use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{GenericArgs, Instance, InstanceKind, TyCtxt, TypeVisitableExt, TypingEnv};
use smallvec::SmallVec;

use super::builder::{PendingCall, build_body, compute_mir_loop_bbs};
use super::constraint::{Constraint, ConstraintSet};
use super::context::{CallSite, Context, ContextPolicy, KCallSite};
use super::interproc::FuncMap;
use super::loc::{AbstractLoc, CiKey, ContextId, FieldPath, LocArena, LocId, ProjElem};
use super::model::{CallNodes, ModelRegistry};
use super::result::PointsToResult;
use super::solver::Solver;
use super::typeutil::{LeafFieldCache, leaf_field_paths_cached};
use crate::frontend::crate_scope::CrateExpansionPolicy;

/// Reserved synthetic function id for interprocedural temporary `LocId`s created
/// by [`PointerAnalysis::fresh_temp_loc`]. Keeping this disjoint from real
/// `FuncMap` ids (`0, 1, 2, ...`) prevents collisions with per-body `PlaceWalk`
/// temporary locals (`base >= 1_000_000`) in function `0`.
pub(crate) const INTERPROC_TEMP_FUNC_ID: u32 = u32::MAX;

pub struct PointerAnalysis<'tcx> {
    tcx: TyCtxt<'tcx>,
    arena: LocArena,
    constraints: ConstraintSet,
    funcs: FuncMap<'tcx>,
    registry: ModelRegistry,
    policy: KCallSite,
    /// `(instance, context)` pairs already translated.
    built: FxHashSet<(Instance<'tcx>, Context)>,
    /// Instances translated in at least one calling context.
    built_instances: FxHashSet<Instance<'tcx>>,
    /// Closure DefId → def-site environment heaps (from each construction site).
    closure_envs: FxHashMap<DefId, SmallVec<[LocId; 2]>>,
    /// Closure DefId → captured environment field paths (base slots + nested
    /// leaf paths of aggregate upvars).
    closure_env_paths: FxHashMap<DefId, SmallVec<[FieldPath; 16]>>,
    /// Closure instances built under a context, kept persistent across all
    /// `build_queue` passes so newly discovered construction-site heaps in
    /// later seeding, `extend_from_callgraph`, or indirect-call rounds still
    /// bind cleanly.
    built_closures: Vec<(Instance<'tcx>, ContextId, u32)>,
    built_closures_seen: FxHashSet<(ContextId, u32)>,
    bound_closure_heaps: FxHashSet<(ContextId, u32, LocId)>,
    bound_closure_paths: FxHashSet<(ContextId, u32, LocId, FieldPath)>,
    /// Monotonic counter for temporary loc ids used by interprocedural binding.
    temp_counter: u32,
    /// LocIds belonging to loop allocations or container-indexed elements.
    summary_nodes: FxHashSet<LocId>,
    /// Reverse value-flow edges `src -> dst`: a value at `src` flows to `dst`
    /// through `Copy` (moves/copies) or is stored into `dst` (a pointee of a
    /// `Store` address). Ownership-insensitive: moves carry the value just like
    /// copies, since the Petri net (not Rust move semantics) drives control
    /// flow. Used by [`Self::stored_into`] to match a value (e.g. the result of
    /// `Condvar::new()`) to the references that point at its heap slot.
    value_flow_succ: FxHashMap<LocId, FxHashSet<LocId>>,
    /// Maps tagged fn-item globals and closure heaps (by `CiKey`) to their monomorphized `Instance`.
    fn_targets: FxHashMap<CiKey, Instance<'tcx>>,
    fn_obj_ids: FxHashMap<Instance<'tcx>, u64>,
    /// Unresolved indirect / `dyn Fn` calls awaiting fixed-point target discovery inside `solve`.
    indirect_calls: Vec<(Instance<'tcx>, u32, ContextId, Context, PendingCall<'tcx>)>,
    bound_indirect: FxHashSet<(ContextId, u32, u32, Instance<'tcx>)>,
    /// Per-function cached MIR loop basic blocks (reused across k-CFA contexts).
    loop_bbs_cache: FxHashMap<DefId, Rc<FxHashSet<u32>>>,
    /// Per-type cached leaf field paths (reused across assignments/calls/contexts).
    leaf_cache: LeafFieldCache<'tcx>,
    /// Per-call-signature cached `ModelRegistry` match index.
    model_cache: FxHashMap<(DefId, GenericArgs<'tcx>, usize), Option<usize>>,
    /// Cached `tcx.def_path_str(def_id)` strings.
    def_path_cache: FxHashMap<DefId, Rc<str>>,
    expansion_policy: CrateExpansionPolicy,
}

impl<'tcx> PointerAnalysis<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self::with_k(tcx, 0)
    }

    /// Create an analysis with call-site sensitivity depth `k` (`0` = context
    /// insensitive, `1` = last call site, etc.).
    pub fn with_k(tcx: TyCtxt<'tcx>, k: usize) -> Self {
        Self::with_k_and_policy(tcx, k, CrateExpansionPolicy::local_only(""))
    }

    /// Create an analysis with call-site sensitivity depth `k` and a layered
    /// cross-crate expansion policy.
    pub fn with_k_and_policy(
        tcx: TyCtxt<'tcx>,
        k: usize,
        expansion_policy: CrateExpansionPolicy,
    ) -> Self {
        Self {
            tcx,
            arena: LocArena::default(),
            constraints: ConstraintSet::default(),
            funcs: FuncMap::default(),
            registry: ModelRegistry::builtin(),
            policy: KCallSite::new(k),
            built: FxHashSet::default(),
            built_instances: FxHashSet::default(),
            closure_envs: FxHashMap::default(),
            closure_env_paths: FxHashMap::default(),
            built_closures: Vec::new(),
            built_closures_seen: FxHashSet::default(),
            bound_closure_heaps: FxHashSet::default(),
            bound_closure_paths: FxHashSet::default(),
            temp_counter: 1_000_000,
            summary_nodes: FxHashSet::default(),
            value_flow_succ: FxHashMap::default(),
            fn_targets: FxHashMap::default(),
            fn_obj_ids: FxHashMap::default(),
            indirect_calls: Vec::new(),
            bound_indirect: FxHashSet::default(),
            loop_bbs_cache: FxHashMap::default(),
            leaf_cache: FxHashMap::default(),
            model_cache: FxHashMap::default(),
            def_path_cache: FxHashMap::default(),
            expansion_policy,
        }
    }

    /// Returns `true` if `instance` has already been translated in at least one
    /// calling context.
    pub fn has_built_any_context(&self, instance: Instance<'tcx>) -> bool {
        self.built_instances.contains(&instance)
    }

    /// Mutable access to the model registry for registering extra models.
    /// Clears the match cache so newly registered models take effect immediately.
    pub fn registry_mut(&mut self) -> &mut ModelRegistry {
        self.model_cache.clear();
        &mut self.registry
    }

    /// Build constraints for every function reachable by direct calls from
    /// `roots` (entered under the empty context). Safe to call multiple times;
    /// already-built `(instance, context)` pairs are skipped. Returns the
    /// number of newly translated user MIR bodies.
    pub fn build_reachable<I>(&mut self, roots: I) -> usize
    where
        I: IntoIterator<Item = Instance<'tcx>>,
    {
        let queue: VecDeque<(Instance<'tcx>, Context)> =
            roots.into_iter().map(|i| (i, Context::empty())).collect();
        self.build_queue(queue)
    }

    fn build_queue(&mut self, mut queue: VecDeque<(Instance<'tcx>, Context)>) -> usize {
        let mut newly_built = 0usize;
        while let Some((inst, ctx)) = queue.pop_front() {
            if !self.built.insert((inst, ctx.clone())) {
                continue;
            }
            // Only user `Item` instances have safely-materializable MIR;
            // intrinsics / shims / virtual dispatch would ICE in `instance_mir`.
            if !Self::is_user_item(self.tcx, inst) {
                self.built_instances.insert(inst);
                continue;
            }
            let body = self.tcx.instance_mir(inst.def);
            if body.source.promoted.is_some() {
                self.built_instances.insert(inst);
                continue;
            }
            self.built_instances.insert(inst);
            newly_built += 1;
            let func = self.funcs.intern(inst);
            let ctx_id = self.arena.intern_context(ctx.clone());
            let loop_bbs = self
                .loop_bbs_cache
                .entry(inst.def_id())
                .or_insert_with(|| Rc::new(compute_mir_loop_bbs(body)))
                .clone();
            let pending = build_body(
                self.tcx,
                body,
                func,
                ctx_id,
                inst,
                &self.registry,
                &self.expansion_policy,
                &loop_bbs,
                &mut self.arena,
                &mut self.constraints,
                &mut self.closure_envs,
                &mut self.closure_env_paths,
                &mut self.summary_nodes,
                &mut self.fn_targets,
                &mut self.fn_obj_ids,
                &mut self.leaf_cache,
                &mut self.model_cache,
                &mut self.def_path_cache,
            );
            if Self::is_closure(self.tcx, inst) && self.built_closures_seen.insert((ctx_id, func)) {
                self.built_closures.push((inst, ctx_id, func));
            }
            for pc in pending {
                self.resolve_pending(inst, func, ctx_id, &ctx, pc, &mut queue);
            }
        }

        // Phase 2: bind every built closure's env param (`_1`) to any newly
        // discovered environment heaps / captured paths across all passes.
        let closures_snapshot = self.built_closures.clone();
        for (inst, ctx_id, func) in closures_snapshot {
            let Some(heaps) = self.closure_envs.get(&inst.def_id()).cloned() else {
                continue;
            };
            let paths = self.closure_env_paths.get(&inst.def_id()).cloned();
            let empty = self.arena.empty_path();
            let env_node = self.arena.var_ctx_id(ctx_id, func, 1, empty);
            let is_coroutine = self.tcx.is_coroutine(inst.def_id());
            let mut upvar_count_cache: Option<u32> = None;
            for heap in heaps {
                if self.bound_closure_heaps.insert((ctx_id, func, heap)) {
                    if is_coroutine {
                        // Async-fn coroutine: `_1` is `Pin<&mut State>` and the
                        // captured upvars are read through the state pointer
                        // `_1.0` (deref → `(*_1.0).variant#N.k`), not through
                        // `_1.field_i` like a closure. Point the state pointer
                        // `_1.0` at the state heap where the upvars were stored
                        // by the coroutine aggregate.
                        let state_ptr_path =
                            self.arena.extend_path(empty, ProjElem::Field(0));
                        let state_ptr = self
                            .arena
                            .var_ctx_id(ctx_id, func, 1, state_ptr_path);
                        self.constraints
                            .add(Constraint::AddressOf { dst: state_ptr, obj: heap });
                        continue;
                    }
                    self.constraints
                        .add(Constraint::AddressOf { dst: env_node, obj: heap });
                    let upvar_count = *upvar_count_cache.get_or_insert_with(|| {
                        if self.tcx.is_closure_like(inst.def_id())
                            && let Some(env_ty) = self
                                .tcx
                                .instance_mir(inst.def)
                                .local_decls
                                .get(rustc_middle::mir::Local::from_usize(1))
                                .map(|d| {
                                    let typing_env = TypingEnv::post_analysis_no_rigid_aliases(
                                        self.tcx,
                                        inst.def_id(),
                                    );
                                    crate::util::safe_instantiate_mir_ty(
                                        self.tcx,
                                        inst,
                                        typing_env,
                                        d.ty,
                                    )
                                })
                        {
                            match env_ty.peel_refs().kind() {
                                rustc_middle::ty::TyKind::Closure(_, args) => {
                                    args.as_closure().upvar_tys().len() as u32
                                }
                                rustc_middle::ty::TyKind::CoroutineClosure(_, args) => {
                                    args.as_coroutine_closure().upvar_tys().len() as u32
                                }
                                _ => paths.as_ref().map_or(0, |ps| ps.len() as u32),
                            }
                        } else {
                            paths.as_ref().map_or(0, |ps| ps.len() as u32)
                        }
                    });
                    // Bind the exact captured base upvar slots (`_1.field_i`).
                    for i in 0..upvar_count {
                        let field_path =
                            self.arena.extend_path(empty, ProjElem::Field(i));
                        let env_field = self.arena.var_ctx_id(ctx_id, func, 1, field_path);
                        if let Some(heap_field) = self.arena.project(heap, field_path) {
                            self.constraints
                                .add(Constraint::Copy { dst: env_field, src: heap_field });
                        }
                    }
                }
                if is_coroutine {
                    continue;
                }
                // Bind any newly discovered nested leaf paths of aggregate upvars.
                if let Some(paths) = &paths {
                    for &p in paths {
                        if self.arena.path(p).is_empty()
                            || !self.bound_closure_paths.insert((ctx_id, func, heap, p))
                        {
                            continue;
                        }
                        let env_field = self.arena.var_ctx_id(ctx_id, func, 1, p);
                        if let Some(heap_field) = self.arena.project(heap, p) {
                            self.constraints.add(Constraint::Copy {
                                dst: env_field,
                                src: heap_field,
                            });
                        }
                    }
                }
            }
        }
        newly_built
    }

    /// Whether `inst` is a closure (or coroutine) instance whose body reads its
    /// captured upvars through the environment param.
    fn is_closure(tcx: TyCtxt<'tcx>, inst: Instance<'tcx>) -> bool {
        matches!(inst.def, InstanceKind::Item(_)) && tcx.is_closure_like(inst.def_id())
    }

    fn resolve_pending(
        &mut self,
        caller: Instance<'tcx>,
        caller_func: u32,
        caller_ctx_id: ContextId,
        caller_ctx: &Context,
        pc: PendingCall<'tcx>,
        queue: &mut VecDeque<(Instance<'tcx>, Context)>,
    ) {
        if let Some((def_id, substs)) = pc.callee {
            // Use the caller's typing environment to resolve the callee instance.
            // For closures, substs contains captured upvars from the caller's scope,
            // so we resolve them in the caller's environment.
            let typing_env = TypingEnv::post_analysis_no_rigid_aliases(self.tcx, caller.def_id());
            let resolved =
                crate::util::safe_resolve_instance(self.tcx, typing_env, def_id, substs);
            if let Some(callee) = resolved
                && self.expansion_policy.allows_def_for_cir(self.tcx, callee.def_id())
            {
                if Self::is_user_item(self.tcx, callee) {
                    let body = self.tcx.instance_mir(callee.def);
                    if body.source.promoted.is_none() {
                        let site = CallSite {
                            func: caller_func,
                            bb: pc.bb,
                        };
                        let callee_ctx = self.policy.extend(caller_ctx.clone(), site);
                        self.bind_pending_callee(callee, callee_ctx.clone(), body.arg_count, &pc);
                        if !self.built.contains(&(callee, callee_ctx.clone())) {
                            queue.push_back((callee, callee_ctx));
                        }
                        return;
                    }
                }
            }
            if self.apply_external_future_model(def_id, &pc) {
                return;
            }
        }
        // Indirect, unresolved, intrinsic/shim, or no MIR: record if `callee_node` is present
        // so `solve()` can bind resolved `fn_targets` iteratively, plus apply conservative fallback.
        if pc.callee_node.is_some() {
            self.indirect_calls
                .push((caller, caller_func, caller_ctx_id, caller_ctx.clone(), pc.clone()));
        }
        self.apply_unknown(pc);
    }

    /// Whether `inst` is a user `Item` with available MIR that can be safely
    /// materialized by `instance_mir`. Intrinsics, compiler shims (drop/clone
    /// glue, fn-ptr/closure shims), and virtual dispatch are excluded — they
    /// either ICE in `instance_mir` or carry no user pointer flow — and are
    /// handled by the conservative call model instead.
    fn is_user_item(tcx: TyCtxt<'tcx>, inst: Instance<'tcx>) -> bool {
        matches!(inst.def, InstanceKind::Item(_)) && tcx.is_mir_available(inst.def_id())
    }

    fn bind_pending_callee(
        &mut self,
        callee: Instance<'tcx>,
        callee_ctx: Context,
        arg_count: usize,
        pc: &PendingCall<'tcx>,
    ) {
        if pc.is_fn_trait_call
            && Self::is_closure(self.tcx, callee)
            && self
                .expansion_policy
                .allows_closure_or_fn_target(self.tcx, callee.def_id())
        {
            let mut unpacked: SmallVec<[Option<LocId>; 4]> = SmallVec::new();
            unpacked.push(pc.args.first().copied().flatten());
            let tuple_arg = pc.args.get(1).copied().flatten();
            let user_arity = arg_count.saturating_sub(1);
            let empty = self.arena.empty_path();
            for j in 0..user_arity {
                let elem_loc = tuple_arg.and_then(|tl| {
                    let fp = self.arena.extend_path(empty, ProjElem::Field(j as u32));
                    self.arena.project(tl, fp)
                });
                unpacked.push(elem_loc);
            }
            let mut effective_pc = pc.clone();
            effective_pc.args = unpacked;
            self.bind_callee(callee, callee_ctx, arg_count, &effective_pc);
        } else {
            self.bind_callee(callee, callee_ctx, arg_count, pc);
        }
    }

    /// Emit interprocedural binding constraints between a call site and an
    /// analyzable callee (`param ⊇ arg`, `dest ⊇ callee._0`). Callee nodes are
    /// created under `callee_ctx`.
    fn bind_callee(
        &mut self,
        callee: Instance<'tcx>,
        callee_ctx: Context,
        arg_count: usize,
        pc: &PendingCall<'tcx>,
    ) {
        let callee_func = self.funcs.intern(callee);
        let callee_ctx_id = self.arena.intern_context(callee_ctx);
        let body = self.tcx.instance_mir(callee.def);
        let typing_env = TypingEnv::post_analysis_no_rigid_aliases(self.tcx, callee.def_id());
        let empty = self.arena.empty_path();

        // return: dest ⊇ callee._0 (plus prefix-inclusive field expansion for aggregate returns).
        let ret = self.arena.var_ctx_id(callee_ctx_id, callee_func, 0, empty);
        self.constraints
            .add(Constraint::Copy { dst: pc.dest, src: ret });
        let ret_ty = body.local_decls[rustc_middle::mir::Local::from_usize(0)].ty;
        let ret_ty = crate::util::safe_instantiate_mir_ty(self.tcx, callee, typing_env, ret_ty);
        let ret_paths = leaf_field_paths_cached(
            self.tcx,
            typing_env,
            ret_ty,
            &mut self.arena,
            &self.expansion_policy,
            &mut self.leaf_cache,
        );
        let mut copied_prefixes: FxHashSet<FieldPath> = FxHashSet::default();
        for p in ret_paths {
            let elems: Vec<ProjElem> = self.arena.path(p).to_vec();
            let mut prefix = empty;
            for e in elems {
                prefix = self.arena.extend_path(prefix, e);
                if copied_prefixes.insert(prefix)
                    && let (Some(dst_f), Some(ret_f)) = (
                        self.arena.project(pc.dest, prefix),
                        self.arena.project(ret, prefix),
                    )
                {
                    self.constraints.add(Constraint::Copy {
                        dst: dst_f,
                        src: ret_f,
                    });
                }
            }
        }

        // params: callee._i ⊇ arg_i, plus field-wise expansion for aggregate params.
        for i in 1..=arg_count {
            let Some(Some(arg)) = pc.args.get(i - 1).copied() else {
                continue;
            };
            let param = self
                .arena
                .var_ctx_id(callee_ctx_id, callee_func, i as u32, empty);
            self.constraints
                .add(Constraint::Copy { dst: param, src: arg });

            // Field expansion: for each leaf field path p of the param's type,
            // `param·p ⊇ value-at(arg·p)`. We must project the arg's *pointees*
            // by p and then read the value there (Offset then Load); a plain
            // `Copy` from `arg·p` only reads the arg's own (usually empty) field
            // slot and silently drops by-value aggregate params (e.g. a
            // `SharedPtr(*mut i32)` passed by value into `as_ptr`). For a
            // reference-to-local arg the two readings coincide, so this stays
            // sound for the shared-struct-field patterns too.
            let param_ty = body.local_decls[rustc_middle::mir::Local::from_usize(i)].ty;
            let param_ty =
                crate::util::safe_instantiate_mir_ty(self.tcx, callee, typing_env, param_ty);
            let paths = leaf_field_paths_cached(
                self.tcx,
                typing_env,
                param_ty,
                &mut self.arena,
                &self.expansion_policy,
                &mut self.leaf_cache,
            );
            for p in paths {
                if self.arena.path(p).is_empty() {
                    continue;
                }
                if let Some(pj) = self.arena.project(param, p) {
                    // Pointer/ref arg: the struct is the arg's pointee, so
                    // project the pointees by p and read the value there.
                    let temp = self.fresh_temp_loc();
                    self.constraints.add(Constraint::Offset {
                        dst: temp,
                        src: arg,
                        suffix: p,
                    });
                    self.constraints.add(Constraint::Load {
                        dst: pj,
                        src: temp,
                    });
                    // By-value aggregate arg: the struct *is* the arg value, so
                    // its fields live in the arg's own field slots (`arg·p`).
                    // Copy those directly (a no-op when the arg is a reference).
                    if let AbstractLoc::Var {
                        ctx: actx,
                        func: afunc,
                        base: abase,
                        path: apath,
                    } = *self.arena.loc(arg)
                    {
                        if self.arena.path(apath).is_empty() {
                            let arg_field = self.arena.var_ctx_id(actx, afunc, abase, p);
                            self.constraints.add(Constraint::Copy {
                                dst: pj,
                                src: arg_field,
                            });
                        }
                    }
                }
            }
        }
    }

    fn apply_external_future_model(&mut self, def_id: DefId, pc: &PendingCall<'tcx>) -> bool {
        let path = self.tcx.def_path_str(def_id);
        let is_into_future = path == "core::future::into_future::IntoFuture::into_future"
            || path == "std::future::IntoFuture::into_future"
            || (path.starts_with("core::future::into_future::") && path.ends_with("::into_future"));
        if is_into_future && pc.args.len() == 1 {
            if let Some(Some(arg0)) = pc.args.first().copied() {
                self.constraints.add(Constraint::Copy {
                    dst: pc.dest,
                    src: arg0,
                });
            }
            return true;
        }
        let is_future_poll = path == "core::future::future::Future::poll"
            || path == "std::future::Future::poll"
            || (path.starts_with("core::future::") && path.ends_with("::poll"));
        if is_future_poll && pc.args.len() == 2 {
            if let Some(Some(arg0)) = pc.args.first().copied() {
                self.constraints.add(Constraint::Copy {
                    dst: pc.dest,
                    src: arg0,
                });
                self.constraints.add(Constraint::Load {
                    dst: pc.dest,
                    src: arg0,
                });
                let empty = self.arena.empty_path();
                let f0 = self.arena.extend_path(empty, ProjElem::Field(0));
                if let Some(dest_f0) = self.arena.project(pc.dest, f0) {
                    self.constraints.add(Constraint::Copy {
                        dst: dest_f0,
                        src: arg0,
                    });
                    self.constraints.add(Constraint::Load {
                        dst: dest_f0,
                        src: arg0,
                    });
                }
            }
            return true;
        }
        false
    }

    fn apply_unknown(&mut self, pc: PendingCall<'tcx>) {
        let fresh_ptr = pc
            .mut_ref_args
            .iter()
            .any(|&m| m)
            .then(|| self.fresh_temp_loc());
        let nodes = CallNodes {
            dest: pc.dest,
            args: pc.args,
            mut_ref_args: pc.mut_ref_args,
            fresh_heap: pc.fresh_heap,
            fresh_ptr,
        };
        self.registry.apply_unknown(&nodes, &mut self.constraints);
    }

    /// Solve the accumulated constraints and return a query facade.
    pub fn solve(&mut self) -> PointsToResult {
        let mut pts = Solver::new(self.arena.loc_count()).solve(&self.constraints, &mut self.arena);

        for _round in 0..4 {
            let mut new_targets: VecDeque<(Instance<'tcx>, Context)> = VecDeque::new();
            let mut any_bound = false;
            let indirect = self.indirect_calls.clone();
            for (_caller, caller_func, caller_ctx_id, caller_ctx, pc) in indirect {
                let Some(cnode) = pc.callee_node else {
                    continue;
                };
                let mut resolved_insts: Vec<Instance<'tcx>> = Vec::new();
                for &pt in pts.points_to(cnode) {
                    if let Some(&inst) = self.fn_targets.get(&self.arena.ci_key(pt)) {
                        resolved_insts.push(inst);
                    }
                    for &pt2 in pts.points_to(pt) {
                        if let Some(&inst) = self.fn_targets.get(&self.arena.ci_key(pt2)) {
                            resolved_insts.push(inst);
                        }
                    }
                }
                for callee in resolved_insts {
                    if !self
                        .expansion_policy
                        .allows_closure_or_fn_target(self.tcx, callee.def_id())
                        || callee.args.has_non_region_param()
                        || !Self::is_user_item(self.tcx, callee)
                    {
                        continue;
                    }
                    if !self
                        .bound_indirect
                        .insert((caller_ctx_id, caller_func, pc.bb, callee))
                    {
                        continue;
                    }
                    let body = self.tcx.instance_mir(callee.def);
                    if body.source.promoted.is_some() {
                        continue;
                    }
                    let site = CallSite {
                        func: caller_func,
                        bb: pc.bb,
                    };
                    let callee_ctx = self.policy.extend(caller_ctx.clone(), site);
                    self.bind_pending_callee(callee, callee_ctx.clone(), body.arg_count, &pc);
                    any_bound = true;
                    if !self.built.contains(&(callee, callee_ctx.clone())) {
                        new_targets.push_back((callee, callee_ctx));
                    }
                }
            }
            if !any_bound && new_targets.is_empty() {
                break;
            }
            if !new_targets.is_empty() {
                self.build_queue(new_targets);
            }
            pts = Solver::new(self.arena.loc_count()).solve(&self.constraints, &mut self.arena);
        }

        // Build the reverse value-flow graph once from the constraints and the
        // solved relation:
        // - `Copy { dst, src }` carries the value at `src` to `dst` (a move is
        //   treated like a copy — the Petri net, not move semantics, drives
        //   control flow, so a moved value keeps flowing).
        // - `Store { dst, src }` puts `src`'s value into every pointee of
        //   `dst` (the storage location), resolved from the solved points-to.
        let mut value_flow_succ: FxHashMap<LocId, FxHashSet<LocId>> = FxHashMap::default();
        for c in self.constraints.iter() {
            match *c {
                Constraint::Copy { dst, src } => {
                    value_flow_succ.entry(src).or_default().insert(dst);
                }
                Constraint::Store { dst, src } => {
                    for &storage in pts.points_to(dst) {
                        value_flow_succ.entry(src).or_default().insert(storage);
                    }
                }
                _ => {}
            }
        }
        self.value_flow_succ = value_flow_succ;

        PointsToResult::new(pts)
    }

    /// Existing `func` id for an instance, or `None` if it was never built.
    pub fn func_id(&self, instance: Instance<'tcx>) -> Option<u32> {
        self.funcs.get_id(&instance)
    }

    /// All context-qualified node ids for a function-local variable (the local
    /// itself, empty field path), across every calling context that was built.
    /// `local = 0` is the return place; `1..=arg_count` are parameters.
    pub fn var_nodes(&self, instance: Instance<'tcx>, local: u32) -> SmallVec<[LocId; 4]> {
        let Some(func) = self.funcs.get_id(&instance) else {
            return SmallVec::new();
        };
        SmallVec::from_slice(self.arena.var_empty_locs(func, local))
    }

    pub fn resolve_indirect_callees(
        &self,
        result: &PointsToResult,
        caller: Instance<'tcx>,
        local: u32,
    ) -> Vec<Instance<'tcx>> {
        let mut out: Vec<Instance<'tcx>> = Vec::new();
        let mut seen: FxHashSet<Instance<'tcx>> = FxHashSet::default();
        for node in self.var_nodes(caller, local) {
            for &pt in result.points_to(node) {
                let ck1 = self.arena.ci_key(pt);
                if let Some(&inst) = self.fn_targets.get(&ck1)
                    && seen.insert(inst)
                {
                    out.push(inst);
                }
                for &pt2 in result.points_to(pt) {
                    let ck2 = self.arena.ci_key(pt2);
                    if let Some(&inst) = self.fn_targets.get(&ck2)
                        && seen.insert(inst)
                    {
                        out.push(inst);
                    }
                }
            }
        }
        out
    }

    /// Context-insensitive points-to set for a local: the union over all
    /// contexts, with pointees collapsed to their context-insensitive identity.
    pub fn collapsed_points_to(
        &self,
        result: &PointsToResult,
        instance: Instance<'tcx>,
        local: u32,
    ) -> FxHashSet<CiKey> {
        let mut keys = FxHashSet::default();
        for node in self.var_nodes(instance, local) {
            for &pointee in result.points_to(node) {
                keys.insert(self.arena.ci_key(pointee));
            }
        }
        keys
    }

    /// Sound context-insensitive may-alias: two locals may alias if their
    /// context-collapsed points-to sets share a context-insensitive location.
    pub fn collapsed_may_alias(
        &self,
        result: &PointsToResult,
        a: Instance<'tcx>,
        a_local: u32,
        b: Instance<'tcx>,
        b_local: u32,
    ) -> bool {
        let sa = self.collapsed_points_to(result, a, a_local);
        if sa.is_empty() {
            return false;
        }
        let sb = self.collapsed_points_to(result, b, b_local);
        !sa.is_disjoint(&sb)
    }

    /// Collapsed points-to for a receiver that may carry a single field
    /// projection (an `AliasId.field`), covering every MIR access shape:
    /// - the direct field slot `V_local.field`,
    /// - the offset into every pointee of the base slot, `*V_local.field`.
    ///
    /// The last shape is what resolves closure upvar receivers (`(*env).field`
    /// where `env` points at the captured environment heap) and `&(*self).mu`
    /// receivers to the object stored at the field.
    ///
    /// With a field projection, only the *field-specific* slots/pointees are
    /// emitted. Including the base var slot or the whole base pointee would
    /// make every field of the same base alias each other (e.g. `self.mu1`
    /// aliasing `self.rw1`), collapsing distinct locks into one resource.
    pub fn collapsed_receiver_points_to(
        &mut self,
        result: &PointsToResult,
        instance: Instance<'tcx>,
        local: u32,
        field: Option<u32>,
    ) -> FxHashSet<CiKey> {
        let mut keys = FxHashSet::default();
        let Some(func) = self.funcs.get_id(&instance) else {
            return keys;
        };
        let field_path = field.map(|f| {
            let empty = self.arena.empty_path();
            self.arena.extend_path(empty, ProjElem::Field(f))
        });

        // O(1) lookup of base var node ids via `LocArena::var_empty_locs`.
        let base_nodes: SmallVec<[LocId; 4]> =
            SmallVec::from_slice(self.arena.var_empty_locs(func, local));
        let mut base_pointees: Vec<LocId> = Vec::new();
        for &id in &base_nodes {
            base_pointees.extend(result.points_to(id).iter().copied());
        }

        match field_path {
            Some(fpath) => {
                for &id in &base_nodes {
                    if let Some(projected) = self.arena.project(id, fpath) {
                        keys.extend(
                            result
                                .points_to(projected)
                                .iter()
                                .map(|&p| self.arena.ci_key(p)),
                        );
                    }
                }
                for &pointee in &base_pointees {
                    if let Some(projected) = self.arena.project(pointee, fpath) {
                        keys.insert(self.arena.ci_key(projected));
                        keys.extend(
                            result
                                .points_to(projected)
                                .iter()
                                .map(|&p| self.arena.ci_key(p)),
                        );
                    }
                }
            }
            None => {
                for &id in &base_nodes {
                    keys.insert(self.arena.ci_key(id));
                    // A value local (no pointees) has no forward points-to;
                    // its identity is the heap slots it is stored into. Include
                    // those destinations so e.g. a `Condvar::new()` result can
                    // be matched to the `&Condvar` reference inside a spawned
                    // closure that dereferences the shared `Arc`.
                    // Only fall back to `stored_into` when no calling context resolved
                    // a real pointee; otherwise an empty `Context::empty()` stub leaks
                    // value-flow into shared callees (e.g. `Mutex::lock`) and merges
                    // distinct parameters.
                    if base_pointees.is_empty() && result.points_to(id).is_empty() {
                        keys.extend(self.stored_into(id));
                    }
                }
                for &p in &base_pointees {
                    keys.insert(self.arena.ci_key(p));
                }
            }
        }

        keys
    }

    /// Returns `true` if `local` in `instance` has at least one resolved PTA pointee
    /// (as opposed to only its own `CiKey::Var` / `stored_into` fallback entries).
    pub fn local_has_resolved_pointee(
        &self,
        result: &PointsToResult,
        instance: Instance<'tcx>,
        local: u32,
    ) -> bool {
        let Some(func) = self.funcs.get_id(&instance) else {
            return false;
        };
        self.arena
            .var_empty_locs(func, local)
            .iter()
            .any(|&id| !result.points_to(id).is_empty())
    }

    /// Locations a value at `start` (transitively, through copies/moves) is
    /// stored into, collapsed to context-insensitive keys. Backed by
    /// [`Self::value_flow_succ`]; ownership-insensitive (moves == copies).
    fn stored_into(&self, start: LocId) -> FxHashSet<CiKey> {
        let mut keys = FxHashSet::default();
        let mut visited = FxHashSet::default();
        let mut stack = vec![start];
        visited.insert(start);
        while let Some(n) = stack.pop() {
            if let Some(succs) = self.value_flow_succ.get(&n) {
                for &s in succs {
                    if visited.insert(s) {
                        keys.insert(self.arena.ci_key(s));
                        stack.push(s);
                    }
                }
            }
        }
        keys
    }

    /// May-alias for receivers that may carry a single field projection.
    pub fn compute_summary_cikeys(&self, result: &PointsToResult) -> FxHashSet<CiKey> {
        let mut out = FxHashSet::default();
        for &loc in &self.summary_nodes {
            out.insert(self.arena.ci_key(loc));
            for &pt in result.points_to(loc) {
                out.insert(self.arena.ci_key(pt));
            }
        }
        out
    }

    /// May-alias for receivers that may carry a single field projection.
    pub fn collapsed_may_alias_receiver(
        &mut self,
        result: &PointsToResult,
        a: Instance<'tcx>,
        a_local: u32,
        a_field: Option<u32>,
        b: Instance<'tcx>,
        b_local: u32,
        b_field: Option<u32>,
    ) -> bool {
        let sa = self.collapsed_receiver_points_to(result, a, a_local, a_field);
        if sa.is_empty() {
            return false;
        }
        let sb = self.collapsed_receiver_points_to(result, b, b_local, b_field);
        !sa.is_disjoint(&sb)
    }

    /// Whether `pointer` may point to a location whose context-insensitive
    /// identity matches one of `pointee`'s own collapsed locations.
    pub fn collapsed_points_to_local(
        &self,
        result: &PointsToResult,
        pointer: Instance<'tcx>,
        pointer_local: u32,
        pointee: Instance<'tcx>,
        pointee_local: u32,
    ) -> bool {
        let targets = self.collapsed_points_to(result, pointer, pointer_local);
        if targets.is_empty() {
            return false;
        }
        // The pointee local's own context-insensitive identity (empty path).
        let Some(func) = self.funcs.get_id(&pointee) else {
            return false;
        };
        let Some(empty) = self.arena.empty_path_id() else {
            return false;
        };
        let key = CiKey::Var {
            func,
            base: pointee_local,
            path: empty,
        };
        targets.contains(&key)
    }

    pub fn arena(&self) -> &LocArena {
        &self.arena
    }

    /// A fresh temporary var node (never a real MIR local and in a synthetic
    /// function namespace disjoint from all real `FuncMap` ids) for holding an
    /// intermediate Offset/Load value during interprocedural binding.
    fn fresh_temp_loc(&mut self) -> LocId {
        let base = self.temp_counter;
        self.temp_counter += 1;
        let empty = self.arena.empty_path();
        self.arena
            .var_ctx(Context::empty(), INTERPROC_TEMP_FUNC_ID, base, empty)
    }

    pub fn tcx(&self) -> TyCtxt<'tcx> {
        self.tcx
    }

    pub fn constraints(&self) -> &ConstraintSet {
        &self.constraints
    }

    /// Render the solved points-to relation as a deterministic, human-readable
    /// report. Used for differential comparison against the legacy engine.
    pub fn format_report(&self, result: &PointsToResult) -> String {
        let mut entries: Vec<(LocId, Vec<LocId>)> = result
            .raw()
            .raw()
            .iter()
            .filter(|(_, set)| !set.is_empty())
            .map(|(node, set)| {
                let mut pointees: Vec<LocId> = set.iter().copied().collect();
                pointees.sort_unstable();
                (*node, pointees)
            })
            .collect();
        entries.sort_unstable_by_key(|(node, _)| *node);

        let mut out = String::from("=== PTA Points-To Report (new engine) ===\n");
        out.push_str(&format!("total-locs: {}\n", self.arena.loc_count()));
        out.push_str(&format!("total-constraints: {}\n", self.constraints.len()));
        out.push_str(&format!("nodes-with-pointees: {}\n", entries.len()));
        for (node, pointees) in &entries {
            let lhs = self.fmt_loc(*node);
            let rhs: Vec<String> = pointees.iter().map(|p| self.fmt_loc(*p)).collect();
            out.push_str(&format!("  {} -> {{ {} }}\n", lhs, rhs.join(", ")));
        }
        out.push_str("=== End ===\n");
        out
    }

    fn fmt_loc(&self, id: LocId) -> String {
        match *self.arena.loc(id) {
            AbstractLoc::Var {
                ctx,
                func,
                base,
                path,
            } => {
                let c = self.arena.context(ctx);
                let cx = if c.is_empty() {
                    String::new()
                } else {
                    let sites: Vec<String> = c
                        .as_slice()
                        .iter()
                        .map(|s| format!("{}:{}", s.func, s.bb))
                        .collect();
                    format!("@[{}]", sites.join(","))
                };
                format!("f{}::_{}{}{}", func, base, self.fmt_path(path), cx)
            }
            AbstractLoc::Heap { ctx, site, path } => {
                let c = self.arena.context(ctx);
                let cx = if c.is_empty() {
                    String::new()
                } else {
                    let sites: Vec<String> = c
                        .as_slice()
                        .iter()
                        .map(|s| format!("{}:{}", s.func, s.bb))
                        .collect();
                    format!("@[{}]", sites.join(","))
                };
                format!(
                    "Heap(f{}:bb{}#{}){}{}",
                    site.func,
                    site.bb,
                    site.idx,
                    self.fmt_path(path),
                    cx
                )
            }
            AbstractLoc::Global { def_index, path } => {
                format!("Global({}){}", def_index, self.fmt_path(path))
            }
        }
    }

    fn fmt_path(&self, path: FieldPath) -> String {
        let mut s = String::new();
        for elem in self.arena.path(path) {
            match elem {
                ProjElem::Field(i) => s.push_str(&format!(".{}", i)),
                ProjElem::Deref => s.push_str(".*"),
                ProjElem::Index => s.push_str("[*]"),
            }
        }
        s
    }
}
