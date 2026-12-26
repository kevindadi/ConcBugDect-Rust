//! Whole-program k-CFA pointer analysis driver.
//!
//! # Architecture & Key Invariants
//!
//! - **Worklist MIR translation ([`PointerAnalysis::build_reachable`])**:
//!   Translates reachable user `InstanceKind::Item` MIR bodies under selective
//!   k-CFA calling contexts (skipping pure-scalar signatures and capping
//!   distinct non-empty contexts at `MAX_CONTEXTS_PER_FUNC`).
//! - **Incremental indirect & virtual dispatch fixed point
//!   ([`PointerAnalysis::solve_in_place`])**: Iteratively resolves function
//!   pointers, closures, and `dyn Trait` / `Pin<Box<dyn Future>>` receivers
//!   against the persistent incremental [`SolverState`] up to fixed point,
//!   deferring conservative `UnknownModel` fallbacks until all CallGraph+PTA
//!   expansion rounds converge.
//! - **Exact calling conventions for closures & `fn(...)` coercions**:
//!   [`callee_param_binding_layout`] distinguishes direct/`Fn*` closure calls
//!   (where `args[0]` carries the closure environment `_1` and `args[1..]`
//!   bind `_2..`) from non-capturing closures coerced to `fn(...)` pointers
//!   (where `pc.callee.is_none() && !pc.is_fn_trait_call`, so `args[0..]`
//!   bind directly to `_2..` without shifting off by one).
//! - **Read-only, order-independent receiver export
//!   ([`PointerAnalysis::collapsed_receiver_objects`])**: Resolves arbitrary
//!   `Field`/`ConstIndex`/`Index`/`Deref` access paths strictly via `&self`
//!   without mutating `LocArena`. When an `AliasPath` was truncated at depth
//!   15 (`truncated == true`), [`expand_truncated_arena_descendants`] expands
//!   each final frontier prefix to every overlapping deeper (e.g. depth-16)
//!   interned `LocArena` object and its solved pointees so depth-15 truncated
//!   queries soundly alias depth-16 arena locations.

extern crate rustc_middle;

use std::cell::OnceCell;
use std::collections::VecDeque;
use std::rc::Rc;

use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{
    GenericArg, GenericArgs, Instance, InstanceKind, Ty, TyCtxt, TypeVisitableExt, TypingEnv,
};
use smallvec::SmallVec;

use super::builder::{
    CachedBodyAnalysis, PendingCall, build_body, compute_body_analysis, compute_mir_loop_bbs,
};
use super::constraint::{Constraint, ConstraintSet};
use super::context::{CallSite, Context, ContextPolicy, KCallSite};
use super::interproc::FuncMap;
use super::loc::{
    AbstractLoc, AllocSite, CiKey, ContextId, FIELD_DEPTH_CAP, FieldPath, LocArena, LocId, ProjElem,
};
use super::model::{CallNodes, ModelRegistry};
use super::result::PointsToResult;
use super::solver::SolverState;
use super::typeutil::{LeafFieldCache, is_pure_scalar_ty, leaf_field_paths_cached};
use crate::frontend::crate_scope::CrateExpansionPolicy;

/// Maximum distinct non-empty k-CFA contexts materialized per function before
/// collapsing additional call sites to `Context::empty()`, bounding worst-case
/// context growth on large real-world crates under `k >= 2`.
const MAX_CONTEXTS_PER_FUNC: usize = 32;

/// Base object identity (context-collapsed for `Var`, k-CFA context-preserving
/// for `Heap`, item-keyed for `Global`), independent of access-path suffix.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CiBase {
    Var { func: u32, base: u32 },
    Heap { ctx: ContextId, site: AllocSite },
    Global { def_index: u64 },
}

/// Export-only canonical object identity `(base, path)` produced read-only from
/// a solved [`LocArena`] without mutating or interning new locations during export.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct ExportObjKey {
    pub base: CiBase,
    pub path: SmallVec<[ProjElem; 4]>,
}

/// Reserved synthetic function id for interprocedural temporary `LocId`s created
/// by [`PointerAnalysis::fresh_temp_loc`]. Keeping this disjoint from real
/// `FuncMap` ids (`0, 1, 2, ...`) prevents collisions with per-body `PlaceWalk`
/// temporary locals (`base >= 1_000_000`) in function `0`.
pub(crate) const INTERPROC_TEMP_FUNC_ID: u32 = u32::MAX;

#[derive(Clone)]
struct VirtualCallSite<'tcx> {
    caller: Instance<'tcx>,
    caller_func: u32,
    caller_ctx_id: ContextId,
    caller_ctx: Context,
    trait_method_did: DefId,
    substs: GenericArgs<'tcx>,
    recv_node: LocId,
    pc: PendingCall<'tcx>,
}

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
    /// Closure/coroutine `(ctx_id, func)` pairs whose environment param (`_1` / `_1.0`)
    /// was already bound context-sensitively from a concrete call site in `bind_callee`.
    /// Skipped in the context-insensitive Phase-2 `closure_envs` fallback so k-CFA
    /// isolates distinct call sites (e.g. `async fn` called at multiple `.await`s).
    call_bound_closures: FxHashSet<(ContextId, u32)>,
    bound_closure_heaps: FxHashSet<(ContextId, u32, LocId)>,
    bound_closure_paths: FxHashSet<(ContextId, u32, LocId, FieldPath)>,
    /// Monotonic counter for temporary loc ids used by interprocedural binding.
    temp_counter: u32,
    /// LocIds belonging to loop allocations or container-indexed elements.
    summary_nodes: FxHashSet<LocId>,
    /// Reverse value-flow edges `src -> dst` built lazily on first `stored_into`
    /// query (invalidated whenever new constraints are solved).
    value_flow_succ: OnceCell<FxHashMap<LocId, FxHashSet<LocId>>>,
    /// Maps tagged fn-item globals and closure heaps (by `CiKey`) to their monomorphized `Instance`.
    fn_targets: FxHashMap<CiKey, Instance<'tcx>>,
    fn_obj_ids: FxHashMap<Instance<'tcx>, u64>,
    /// Unresolved indirect / `dyn Fn` calls awaiting fixed-point target discovery inside `solve`.
    indirect_calls: Vec<(Instance<'tcx>, u32, ContextId, Context, PendingCall<'tcx>)>,
    /// Trait-object `InstanceKind::Virtual` call sites resolved via `unsize_sites`.
    virtual_calls: Vec<VirtualCallSite<'tcx>>,
    /// `(src_value_loc, concrete_ty, dyn_ty, dst_field_offset)` tuples recorded at
    /// `PointerCoercion::Unsize` casts.
    unsize_sites: Vec<(LocId, Ty<'tcx>, Ty<'tcx>, FieldPath)>,
    /// Incrementally maintained map from coerced object `CiKey` to `(concrete_ty, dyn_ty)`.
    obj_concrete_tys: FxHashMap<CiKey, SmallVec<[(Ty<'tcx>, Ty<'tcx>); 2]>>,
    /// Last synced `points_to(src_loc).len()` for each entry in `unsize_sites`.
    synced_unsize_pts: Vec<usize>,
    /// Resolved concrete `impl` targets for virtual calls keyed by `(caller, bb)`.
    resolved_virtual_targets: FxHashMap<(Instance<'tcx>, u32), Vec<Instance<'tcx>>>,
    /// Indirect or virtual call sites `(caller_ctx_id, caller_func, bb)` that resolved >= 1 target.
    bound_any_at_site: FxHashSet<(ContextId, u32, u32)>,
    /// Virtual call sites for which conservative `UnknownModel` fallback was already emitted.
    virtual_fallback_applied: FxHashSet<(ContextId, u32, u32)>,
    bound_indirect: FxHashSet<(ContextId, u32, u32, Instance<'tcx>)>,
    /// Per-function cached MIR loop basic blocks (reused across k-CFA contexts).
    loop_bbs_cache: FxHashMap<DefId, Rc<FxHashSet<u32>>>,
    /// Per-instance cached intra-procedural `const_usize_locals` & `SsaPlan`
    /// (reused across k-CFA contexts).
    body_analysis_cache: FxHashMap<Instance<'tcx>, Rc<CachedBodyAnalysis>>,
    /// Per-function distinct non-empty k-CFA contexts allocated so far (budget cap).
    func_contexts: FxHashMap<u32, FxHashSet<Context>>,
    /// Cached check for pure-scalar function signatures (no pointer inputs or outputs).
    pure_scalar_fn_cache: FxHashMap<Instance<'tcx>, bool>,
    /// Per-type cached leaf field paths (reused across assignments/calls/contexts).
    leaf_cache: LeafFieldCache<'tcx>,
    /// Per-call-signature cached `ModelRegistry` match index.
    model_cache: FxHashMap<(DefId, GenericArgs<'tcx>, usize), Option<usize>>,
    /// Cached `tcx.def_path_str(def_id)` strings.
    def_path_cache: FxHashMap<DefId, Rc<str>>,
    /// Already-seeded `(global_key, erased_pointee_ty)` pairs for 2-hop static
    /// container seeding across all translated bodies.
    seeded_globals: FxHashSet<(u64, Ty<'tcx>)>,
    /// Persistent incremental Andersen solver state reused across indirect/virtual
    /// call fixed-point rounds and CallGraph expansion passes.
    solver: SolverState,
    /// Number of constraints already ingested into `solver`.
    synced_constraints: usize,
    /// Instances with exactly one direct static incoming call site in the
    /// call graph, eligible for single-callsite context tunneling under `k >= 1`.
    single_callsite_instances: FxHashSet<Instance<'tcx>>,
    /// Active intra-procedural SSA version of reassigned `Ref`/`RawPtr` locals at
    /// each basic-block terminator: `(func_id, orig_local, bb) -> ssa_local`.
    ssa_term_ver: FxHashMap<(u32, u32, u32), u32>,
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
            call_bound_closures: FxHashSet::default(),
            bound_closure_heaps: FxHashSet::default(),
            bound_closure_paths: FxHashSet::default(),
            temp_counter: 1_000_000,
            summary_nodes: FxHashSet::default(),
            value_flow_succ: OnceCell::new(),
            fn_targets: FxHashMap::default(),
            fn_obj_ids: FxHashMap::default(),
            indirect_calls: Vec::new(),
            virtual_calls: Vec::new(),
            unsize_sites: Vec::new(),
            obj_concrete_tys: FxHashMap::default(),
            synced_unsize_pts: Vec::new(),
            resolved_virtual_targets: FxHashMap::default(),
            bound_any_at_site: FxHashSet::default(),
            virtual_fallback_applied: FxHashSet::default(),
            bound_indirect: FxHashSet::default(),
            loop_bbs_cache: FxHashMap::default(),
            body_analysis_cache: FxHashMap::default(),
            func_contexts: FxHashMap::default(),
            pure_scalar_fn_cache: FxHashMap::default(),
            leaf_cache: FxHashMap::default(),
            model_cache: FxHashMap::default(),
            def_path_cache: FxHashMap::default(),
            seeded_globals: FxHashSet::default(),
            solver: SolverState::default(),
            synced_constraints: 0,
            single_callsite_instances: FxHashSet::default(),
            ssa_term_ver: FxHashMap::default(),
            expansion_policy,
        }
    }

    /// Update the set of instances that have only one direct incoming call site
    /// in the call graph (used for principled single-callsite context tunneling).
    pub fn set_single_callsite_instances(&mut self, set: FxHashSet<Instance<'tcx>>) {
        self.single_callsite_instances = set;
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
            let body_analysis = self
                .body_analysis_cache
                .entry(inst)
                .or_insert_with(|| Rc::new(compute_body_analysis(self.tcx, body, inst)))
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
                &body_analysis,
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
                &mut self.unsize_sites,
                &mut self.ssa_term_ver,
                &mut self.seeded_globals,
            );
            if Self::is_closure(self.tcx, inst) && self.built_closures_seen.insert((ctx_id, func)) {
                self.built_closures.push((inst, ctx_id, func));
            }
            for pc in pending {
                self.resolve_pending(inst, func, ctx_id, &ctx, pc, &mut queue);
            }
        }

        // Phase 2: fallback binding for closures/coroutines that were NOT reached
        // via a concrete call site with an environment argument (e.g. detached
        // stragglers or zero-sized ZST callables). Call-bound closures/coroutines
        // already received their exact call-site environment in `bind_callee`, so
        // skipping them preserves k-CFA isolation across call sites.
        let closures_snapshot = self.built_closures.clone();
        for (inst, ctx_id, func) in closures_snapshot {
            if self.call_bound_closures.contains(&(ctx_id, func)) {
                continue;
            }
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
                crate::util::safe_resolve_instance(self.tcx, typing_env, def_id, substs)
                    .map(|inst| Self::unwrap_callable_instance(self.tcx, inst));
            if let Some(callee) = resolved {
                if matches!(callee.def, InstanceKind::Virtual(..))
                    && let Some(Some(recv_node)) = pc.args.first().copied()
                {
                    self.virtual_calls.push(VirtualCallSite {
                        caller,
                        caller_func,
                        caller_ctx_id,
                        caller_ctx: caller_ctx.clone(),
                        trait_method_did: def_id,
                        substs,
                        recv_node,
                        pc: pc.clone(),
                    });
                    if pc.callee_node.is_some() {
                        self.indirect_calls.push((
                            caller,
                            caller_func,
                            caller_ctx_id,
                            caller_ctx.clone(),
                            pc,
                        ));
                    }
                    return;
                }
                if self.expansion_policy.allows_def_for_cir(self.tcx, callee.def_id())
                    && Self::is_user_item(self.tcx, callee)
                {
                    let body = self.tcx.instance_mir(callee.def);
                    if body.source.promoted.is_none() {
                        let site = CallSite {
                            func: caller_func,
                            bb: pc.bb,
                        };
                        let callee_func = self.funcs.intern(callee);
                        let is_single = self.single_callsite_instances.contains(&callee);
                        let callee_ctx = self.select_callee_context(
                            callee,
                            callee_func,
                            caller_ctx.clone(),
                            site,
                            is_single,
                        );
                        self.bind_pending_callee(callee, callee_ctx.clone(), body.arg_count, &pc);
                        if !self.built.contains(&(callee, callee_ctx.clone())) {
                            queue.push_back((callee, callee_ctx));
                        }
                        return;
                    }
                }
            }
            // Wrapper virtual dispatch for type-erased boxed/pinned futures
            // (`<Pin<Box<dyn Future>> as Future>::poll`, `<Box<dyn Future> as Future>::poll`,
            // `<Pin<&mut dyn Future> as Future>::poll`): rustc resolves these to stdlib's
            // blanket `impl<P: DerefMut<Target: Future>> Future for Pin<P>`, not
            // `InstanceKind::Virtual`. Route them through `virtual_calls` using the
            // peeled `dyn Future` type so concrete coroutine bodies are discovered.
            if self.is_future_poll_def_id(def_id)
                && pc.args.len() == 2
                && let Some(Some(recv_node)) = pc.args.first().copied()
                && let Some(self_ty) = substs.types().next()
                && let Some((dyn_ty, extra_derefs)) = peel_future_self_to_dyn(self.tcx, self_ty)
            {
                let dyn_substs = self.tcx.mk_args_from_iter(
                    std::iter::once(GenericArg::from(dyn_ty)).chain(substs.iter().skip(1)),
                );
                let mut vpc = pc;
                vpc.future_extra_derefs = extra_derefs;
                self.virtual_calls.push(VirtualCallSite {
                    caller,
                    caller_func,
                    caller_ctx_id,
                    caller_ctx: caller_ctx.clone(),
                    trait_method_did: def_id,
                    substs: dyn_substs,
                    recv_node,
                    pc: vpc,
                });
                return;
            }
            if self.apply_external_future_model(def_id, &pc) {
                return;
            }
        }
        // Indirect (`fn` ptr / `dyn Fn` / closure) call: defer conservative
        // `UnknownModel` fallback to `finalize_unresolved_virtual_fallbacks()`
        // so resolved indirect targets are not polluted by `fresh_heap`/`fresh_ptr`.
        if pc.callee_node.is_some() {
            self.indirect_calls
                .push((caller, caller_func, caller_ctx_id, caller_ctx.clone(), pc));
            return;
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

    /// Whether `callee` has strictly pure-scalar parameter and return types
    /// (no references, raw pointers, `usize`/`u64` provenance ints, ADTs,
    /// closures, or coroutines), making k-CFA context cloning unnecessary.
    fn is_pure_scalar_fn(&mut self, callee: Instance<'tcx>) -> bool {
        if let Some(&cached) = self.pure_scalar_fn_cache.get(&callee) {
            return cached;
        }
        let is_scalar = if self.tcx.is_closure_like(callee.def_id()) {
            false
        } else {
            let body = self.tcx.instance_mir(callee.def);
            let typing_env =
                TypingEnv::post_analysis_no_rigid_aliases(self.tcx, callee.def_id());
            (0..=body.arg_count).all(|i| {
                let raw = body.local_decls[rustc_middle::mir::Local::from_usize(i)].ty;
                let ty = crate::util::safe_instantiate_mir_ty(self.tcx, callee, typing_env, raw);
                is_pure_scalar_ty(ty)
            })
        };
        self.pure_scalar_fn_cache.insert(callee, is_scalar);
        is_scalar
    }

    /// Selective k-CFA context derivation: skips context cloning for pure-scalar
    /// signatures and caps distinct non-empty contexts per callee at
    /// `MAX_CONTEXTS_PER_FUNC` to avoid exponential blowup on large crates.
    fn select_callee_context(
        &mut self,
        callee: Instance<'tcx>,
        callee_func: u32,
        caller_ctx: Context,
        site: CallSite,
        is_single_callsite: bool,
    ) -> Context {
        if self.policy.depth() == 0 || self.is_pure_scalar_fn(callee) {
            return Context::empty();
        }
        let cand = self
            .policy
            .extend_for_callee(caller_ctx, site, callee_func, is_single_callsite);
        if cand.is_empty() {
            return cand;
        }
        let entry = self.func_contexts.entry(callee_func).or_default();
        if entry.contains(&cand) {
            return cand;
        }
        if entry.len() < MAX_CONTEXTS_PER_FUNC {
            entry.insert(cand.clone());
            cand
        } else {
            Context::empty()
        }
    }

    /// Unwrap `InstanceKind::Shim(ShimKind::ClosureOnce { closure, .. })`
    /// (produced when a `Fn`/`FnMut` closure is invoked through `FnOnce::call_once`)
    /// to its underlying `InstanceKind::Item(closure)` MIR body.
    fn unwrap_callable_instance(tcx: TyCtxt<'tcx>, inst: Instance<'tcx>) -> Instance<'tcx> {
        if let InstanceKind::Shim(rustc_middle::ty::ShimKind::ClosureOnce { closure, .. }) =
            inst.def
            && tcx.is_mir_available(closure)
        {
            return Instance::new_raw(closure, inst.args);
        }
        inst
    }

    fn bind_pending_callee(
        &mut self,
        callee: Instance<'tcx>,
        callee_ctx: Context,
        arg_count: usize,
        pc: &PendingCall<'tcx>,
    ) {
        if pc.is_fn_trait_call
            && self
                .expansion_policy
                .allows_closure_or_fn_target(self.tcx, callee.def_id())
        {
            let mut unpacked: SmallVec<[Option<LocId>; 4]> = SmallVec::new();
            let is_clo = Self::is_closure(self.tcx, callee);
            if is_clo {
                unpacked.push(pc.args.first().copied().flatten());
            }
            let tuple_arg = pc.args.get(1).copied().flatten();
            let user_arity = if is_clo {
                arg_count.saturating_sub(1)
            } else {
                arg_count
            };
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
                    if let Some(proj_addr) = pc.dest_proj_addr {
                        let addr_f = self.fresh_temp_loc();
                        self.constraints.add(Constraint::Offset {
                            dst: addr_f,
                            src: proj_addr,
                            suffix: prefix,
                        });
                        self.constraints.add(Constraint::Store {
                            dst: addr_f,
                            src: dst_f,
                        });
                    }
                }
            }
        }

        // Determine parameter binding layout across all three calling conventions:
        // 1. Non-capturing closure coerced to `fn(...)` (`callee.is_none() && !is_fn_trait_call`):
        //    no closure-env arg is passed; caller `args[0..]` bind directly to MIR `_2..`.
        // 2. Direct / `Fn*`-trait / spawn closure or coroutine call:
        //    `args[0]` binds environment `_1` (or `_1.0` for coroutines), `args[1..]` bind `_2..`.
        // 3. Ordinary function: `args[0..]` bind `_1..`.
        let is_clo = Self::is_closure(self.tcx, callee);
        let is_coro = self.tcx.is_coroutine(callee.def_id());
        let is_fn_ptr_call = pc.callee.is_none() && !pc.is_fn_trait_call;
        let (bind_env_from_arg0, start_param, arg_shift) =
            callee_param_binding_layout(is_clo, is_coro, is_fn_ptr_call, arg_count);

        if bind_env_from_arg0 {
            if let Some(Some(arg0)) = pc.args.first().copied() {
                self.call_bound_closures.insert((callee_ctx_id, callee_func));
                if is_coro {
                    let state_ptr_path = self.arena.extend_path(empty, ProjElem::Field(0));
                    let state_ptr =
                        self.arena
                            .var_ctx_id(callee_ctx_id, callee_func, 1, state_ptr_path);
                    if pc.args.len() == 1 {
                        // Coroutine passed by value (e.g. `tokio::spawn(async move { .. })`
                        // or `Runtime::block_on(async { .. })`): `arg0` already points
                        // directly to the coroutine state heap `H_coro`.
                        self.constraints.add(Constraint::Copy {
                            dst: state_ptr,
                            src: arg0,
                        });
                    } else {
                        // `Future::poll(self: Pin<&mut Self>, cx)`: peel the outer
                        // `&mut Self` (1 Load) plus any boxed/pinned `dyn Future`
                        // indirection layers (`pc.future_extra_derefs` Loads).
                        let mut cur = self.fresh_temp_loc();
                        self.constraints.add(Constraint::Copy { dst: cur, src: arg0 });
                        if matches!(*self.arena.loc(arg0), AbstractLoc::Var { .. })
                            && let Some(arg0_f0) = self.arena.project(arg0, state_ptr_path)
                        {
                            self.constraints.add(Constraint::Copy {
                                dst: cur,
                                src: arg0_f0,
                            });
                        }
                        let total_loads = 1 + pc.future_extra_derefs as usize;
                        for step in 0..total_loads {
                            let dst = if step + 1 == total_loads {
                                state_ptr
                            } else {
                                self.fresh_temp_loc()
                            };
                            self.constraints.add(Constraint::Load { dst, src: cur });
                            cur = dst;
                        }
                    }
                } else {
                    // Regular closure (`Fn`/`FnMut`/`FnOnce`): `arg0` holds either
                    // `H_clo` directly (`FnOnce` / `ClosureOnce` / `thread::spawn`)
                    // or `&clo` -> `V_clo` -> `H_clo` (`Fn::call` / `FnMut::call_mut`
                    // / `Box<dyn Fn>`). Both flow cleanly into `env_ptr`.
                    let param1 = self
                        .arena
                        .var_ctx_id(callee_ctx_id, callee_func, 1, empty);
                    let env_ptr = self.fresh_temp_loc();
                    self.constraints.add(Constraint::Copy {
                        dst: env_ptr,
                        src: arg0,
                    });
                    self.constraints.add(Constraint::Load {
                        dst: env_ptr,
                        src: arg0,
                    });
                    self.constraints.add(Constraint::Copy {
                        dst: param1,
                        src: env_ptr,
                    });
                    let param_ty = body.local_decls[rustc_middle::mir::Local::from_usize(1)].ty;
                    let param_ty = crate::util::safe_instantiate_mir_ty(
                        self.tcx,
                        callee,
                        typing_env,
                        param_ty,
                    );
                    let paths = leaf_field_paths_cached(
                        self.tcx,
                        typing_env,
                        param_ty,
                        &mut self.arena,
                        &self.expansion_policy,
                        &mut self.leaf_cache,
                    );
                    let mut env_prefixes: FxHashSet<FieldPath> = FxHashSet::default();
                    for p in paths {
                        let elems: Vec<ProjElem> = self.arena.path(p).to_vec();
                        let mut prefix = empty;
                        for e in elems {
                            prefix = self.arena.extend_path(prefix, e);
                            if !env_prefixes.insert(prefix) {
                                continue;
                            }
                            if let Some(pj) = self.arena.project(param1, prefix) {
                                let temp = self.fresh_temp_loc();
                                self.constraints.add(Constraint::Offset {
                                    dst: temp,
                                    src: env_ptr,
                                    suffix: prefix,
                                });
                                self.constraints.add(Constraint::Load {
                                    dst: pj,
                                    src: temp,
                                });
                                if matches!(*self.arena.loc(arg0), AbstractLoc::Var { .. })
                                    && let Some(arg_field) = self.arena.project(arg0, prefix)
                                {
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
        }

        // params: callee._i ⊇ arg_{i - arg_shift}, plus prefix-inclusive field-wise
        // expansion for aggregate params (including non-empty-path args unpacked
        // from `Fn*` call tuples and intermediate wrapper fields such as `Holder.lock`).
        for i in start_param..=arg_count {
            let Some(Some(arg)) = pc.args.get(i - arg_shift).copied() else {
                continue;
            };
            let param = self
                .arena
                .var_ctx_id(callee_ctx_id, callee_func, i as u32, empty);
            self.constraints
                .add(Constraint::Copy { dst: param, src: arg });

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
            let mut param_prefixes: FxHashSet<FieldPath> = FxHashSet::default();
            for p in paths {
                let elems: Vec<ProjElem> = self.arena.path(p).to_vec();
                let mut prefix = empty;
                for e in elems {
                    prefix = self.arena.extend_path(prefix, e);
                    if !param_prefixes.insert(prefix) {
                        continue;
                    }
                    if let Some(pj) = self.arena.project(param, prefix) {
                        // Pointer/ref arg: project pointees by `prefix` and load.
                        let temp = self.fresh_temp_loc();
                        self.constraints.add(Constraint::Offset {
                            dst: temp,
                            src: arg,
                            suffix: prefix,
                        });
                        self.constraints.add(Constraint::Load {
                            dst: pj,
                            src: temp,
                        });
                        // By-value aggregate arg (both empty-path locals and
                        // non-empty-path tuple elements `tuple.j`): copy
                        // `arg·prefix` directly into `param·prefix`.
                        if matches!(*self.arena.loc(arg), AbstractLoc::Var { .. })
                            && let Some(arg_field) = self.arena.project(arg, prefix)
                        {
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

    fn is_future_poll_def_id(&self, def_id: DefId) -> bool {
        if self.tcx.trait_of_assoc(def_id).is_none() {
            return false;
        }
        let path = self.tcx.def_path_str(def_id);
        path == "core::future::future::Future::poll"
            || path == "std::future::Future::poll"
            || (path.starts_with("core::future::") && path.ends_with("::poll"))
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
                let f0_0 = self.arena.extend_path(f0, ProjElem::Field(0));
                let idx = self.arena.extend_path(empty, ProjElem::Index);

                // `Load(arg0)` peels `Pin<&mut Fut>` -> `{ V_fut }` / `{ H_join }` / `{ H_chan[*] }`;
                // a second `Load` reads the inner payload stored by `SpawnHandleModel`
                // (`JoinHandle::await` -> `Poll::Ready(Ok(T))`) or `ChannelRecvAsyncModel`
                // (`mpsc::Receiver::recv().await` -> `Poll::Ready(Some(T))`).
                // `Offset(Load(arg0), [Index])` + `Load` reads `H_oneshot[*]` for
                // `oneshot::Receiver::await` (`Poll::Ready(Ok(T))`).
                let fut_val = self.fresh_temp_loc();
                self.constraints.add(Constraint::Load {
                    dst: fut_val,
                    src: arg0,
                });
                let fut_inner = self.fresh_temp_loc();
                self.constraints.add(Constraint::Load {
                    dst: fut_inner,
                    src: fut_val,
                });
                let chan_slot = self.fresh_temp_loc();
                self.constraints.add(Constraint::Offset {
                    dst: chan_slot,
                    src: fut_val,
                    suffix: idx,
                });
                let chan_slot_inner = self.fresh_temp_loc();
                self.constraints.add(Constraint::Offset {
                    dst: chan_slot_inner,
                    src: fut_inner,
                    suffix: idx,
                });
                let chan_val = self.fresh_temp_loc();
                self.constraints.add(Constraint::Load {
                    dst: chan_val,
                    src: chan_slot,
                });
                self.constraints.add(Constraint::Load {
                    dst: chan_val,
                    src: chan_slot_inner,
                });
                let payload_val = self.fresh_temp_loc();
                self.constraints.add(Constraint::Load {
                    dst: payload_val,
                    src: fut_inner,
                });

                if let Some(dest_f0) = self.arena.project(pc.dest, f0) {
                    self.constraints.add(Constraint::Copy {
                        dst: dest_f0,
                        src: arg0,
                    });
                    self.constraints.add(Constraint::Load {
                        dst: dest_f0,
                        src: arg0,
                    });
                    self.constraints.add(Constraint::Copy {
                        dst: dest_f0,
                        src: fut_inner,
                    });
                    if let Some(proj_addr) = pc.dest_proj_addr {
                        let addr_f0 = self.fresh_temp_loc();
                        self.constraints.add(Constraint::Offset {
                            dst: addr_f0,
                            src: proj_addr,
                            suffix: f0,
                        });
                        self.constraints.add(Constraint::Store {
                            dst: addr_f0,
                            src: dest_f0,
                        });
                    }
                }
                if let Some(dest_f0_0) = self.arena.project(pc.dest, f0_0) {
                    self.constraints.add(Constraint::Copy {
                        dst: dest_f0_0,
                        src: fut_inner,
                    });
                    self.constraints.add(Constraint::Copy {
                        dst: dest_f0_0,
                        src: payload_val,
                    });
                    self.constraints.add(Constraint::Copy {
                        dst: dest_f0_0,
                        src: chan_val,
                    });
                    if let Some(proj_addr) = pc.dest_proj_addr {
                        let addr_f0_0 = self.fresh_temp_loc();
                        self.constraints.add(Constraint::Offset {
                            dst: addr_f0_0,
                            src: proj_addr,
                            suffix: f0_0,
                        });
                        self.constraints.add(Constraint::Store {
                            dst: addr_f0_0,
                            src: dest_f0_0,
                        });
                    }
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
            dest_field0: None,
            dest_field1: None,
            dest_field0_1: None,
            container_elem_addr: None,
            fresh_heap_elem_addr: None,
            deref_arg0: None,
            swap_temps: None,
            closure_arg_ret: None,
            closure_arg_ret_f0: None,
            args: pc.args,
            mut_ref_args: pc.mut_ref_args,
            fresh_heap: pc.fresh_heap,
            fresh_ptr,
        };
        self.registry.apply_unknown(&nodes, &mut self.constraints);
    }

    fn solve_incremental(&mut self) {
        let new_cs = self.constraints.slice_from(self.synced_constraints);
        self.solver.add_constraints(new_cs, self.arena.loc_count());
        self.synced_constraints = self.constraints.len();
        self.solver.solve(&mut self.arena);
        self.value_flow_succ.take();
    }

    /// Solve the accumulated constraints in place up to indirect/virtual-call
    /// fixed point without cloning the solved [`PointsTo`] tables.
    pub fn solve_in_place(&mut self) {
        self.solve_incremental();

        let mut converged = false;
        for _round in 0..16 {
            let mut new_targets: VecDeque<(Instance<'tcx>, Context)> = VecDeque::new();
            let mut any_bound = false;
            let num_indirect = self.indirect_calls.len();
            for idx in 0..num_indirect {
                let (caller_func, caller_ctx_id, cnode, bb) = {
                    let (_, cf, ccid, _, ref pc) = self.indirect_calls[idx];
                    let Some(cnode) = pc.callee_node else {
                        continue;
                    };
                    (cf, ccid, cnode, pc.bb)
                };
                let mut resolved_insts: SmallVec<[Instance<'tcx>; 4]> = SmallVec::new();
                for pt in self.solver.points_to(cnode).iter() {
                    if let Some(&inst) = self.fn_targets.get(&self.arena.ci_key(pt)) {
                        resolved_insts.push(inst);
                    }
                    for pt2 in self.solver.points_to(pt).iter() {
                        if let Some(&inst) = self.fn_targets.get(&self.arena.ci_key(pt2)) {
                            resolved_insts.push(inst);
                        }
                    }
                }
                if resolved_insts.is_empty() {
                    continue;
                }
                let mut pending_callees: SmallVec<[Instance<'tcx>; 4]> = SmallVec::new();
                for callee in resolved_insts {
                    if !self
                        .expansion_policy
                        .allows_closure_or_fn_target(self.tcx, callee.def_id())
                        || callee.args.has_non_region_param()
                        || !Self::is_user_item(self.tcx, callee)
                    {
                        continue;
                    }
                    self.bound_any_at_site.insert((caller_ctx_id, caller_func, bb));
                    if self
                        .bound_indirect
                        .insert((caller_ctx_id, caller_func, bb, callee))
                    {
                        pending_callees.push(callee);
                    }
                }
                if pending_callees.is_empty() {
                    continue;
                }
                let (caller_ctx, pc) = {
                    let (_, _, _, ref cctx, ref pc) = self.indirect_calls[idx];
                    (cctx.clone(), pc.clone())
                };
                for callee in pending_callees {
                    let body = self.tcx.instance_mir(callee.def);
                    if body.source.promoted.is_some() {
                        continue;
                    }
                    let site = CallSite {
                        func: caller_func,
                        bb: pc.bb,
                    };
                    let callee_func = self.funcs.intern(callee);
                    // Do not tunnel single-callsite context at indirect calls.
                    let callee_ctx = self.select_callee_context(
                        callee,
                        callee_func,
                        caller_ctx.clone(),
                        site,
                        false,
                    );
                    self.bind_pending_callee(callee, callee_ctx.clone(), body.arg_count, &pc);
                    any_bound = true;
                    if !self.built.contains(&(callee, callee_ctx.clone())) {
                        new_targets.push_back((callee, callee_ctx));
                    }
                }
            }

            // Virtual dispatch (`&dyn Trait`, `Box<dyn Trait>`, `Arc<dyn Trait>`,
            // `Pin<Box<dyn Future>>`, custom DSTs): incrementally update
            // `obj_concrete_tys` only for `unsize_sites` whose pointee set grew.
            if !self.virtual_calls.is_empty() && !self.unsize_sites.is_empty() {
                if self.synced_unsize_pts.len() < self.unsize_sites.len() {
                    self.synced_unsize_pts.resize(self.unsize_sites.len(), 0);
                }
                for ui in 0..self.unsize_sites.len() {
                    let (src_loc, concrete_ty, dyn_ty, offset) = self.unsize_sites[ui];
                    let cur_len = self.solver.points_to(src_loc).len();
                    if cur_len == self.synced_unsize_pts[ui] {
                        continue;
                    }
                    self.synced_unsize_pts[ui] = cur_len;
                    let has_offset = !self.arena.path(offset).is_empty();
                    let pts_vec: SmallVec<[LocId; 4]> =
                        self.solver.points_to(src_loc).iter().collect();
                    for pt in pts_vec {
                        let ck = self.arena.ci_key(pt);
                        let entry = self.obj_concrete_tys.entry(ck).or_default();
                        if !entry.contains(&(concrete_ty, dyn_ty)) {
                            entry.push((concrete_ty, dyn_ty));
                        }
                        if has_offset && let Some(sub) = self.arena.project(pt, offset) {
                            let sub_ck = self.arena.ci_key(sub);
                            let sub_entry = self.obj_concrete_tys.entry(sub_ck).or_default();
                            if !sub_entry.contains(&(concrete_ty, dyn_ty)) {
                                sub_entry.push((concrete_ty, dyn_ty));
                            }
                        }
                    }
                }

                let num_virtual = self.virtual_calls.len();
                for vi in 0..num_virtual {
                    let (
                        caller,
                        caller_func,
                        caller_ctx_id,
                        trait_method_did,
                        substs,
                        recv_node,
                        extra_derefs,
                        bb,
                    ) = {
                        let vc = &self.virtual_calls[vi];
                        (
                            vc.caller,
                            vc.caller_func,
                            vc.caller_ctx_id,
                            vc.trait_method_did,
                            vc.substs,
                            vc.recv_node,
                            vc.pc.future_extra_derefs,
                            vc.pc.bb,
                        )
                    };
                    let Some(call_trait_did) = self.tcx.trait_of_assoc(trait_method_did) else {
                        continue;
                    };
                    let mut candidate_tys: SmallVec<[Ty<'tcx>; 4]> = SmallVec::new();
                    let mut consider_obj = |ck: CiKey| {
                        if let Some(pairs) = self.obj_concrete_tys.get(&ck) {
                            for &(concrete_ty, dyn_ty) in pairs {
                                if dyn_ty_compatible_with_trait(
                                    self.tcx,
                                    dyn_ty,
                                    call_trait_did,
                                    substs,
                                ) && !candidate_tys.contains(&concrete_ty)
                                {
                                    candidate_tys.push(concrete_ty);
                                }
                            }
                        }
                    };
                    let max_hops = 2usize.max(1 + extra_derefs as usize);
                    let mut frontier: SmallVec<[LocId; 8]> = SmallVec::new();
                    let mut visited_hops: FxHashSet<LocId> = FxHashSet::default();
                    for pt in self.solver.points_to(recv_node).iter() {
                        consider_obj(self.arena.ci_key(pt));
                        if max_hops > 1 && visited_hops.insert(pt) {
                            frontier.push(pt);
                        }
                    }
                    for _hop in 1..max_hops {
                        if frontier.is_empty() {
                            break;
                        }
                        let mut next_frontier: SmallVec<[LocId; 8]> = SmallVec::new();
                        for cur in frontier {
                            for pt in self.solver.points_to(cur).iter() {
                                consider_obj(self.arena.ci_key(pt));
                                if visited_hops.insert(pt) {
                                    next_frontier.push(pt);
                                }
                            }
                        }
                        frontier = next_frontier;
                    }
                    if candidate_tys.is_empty() || substs.is_empty() {
                        continue;
                    }
                    let typing_env =
                        TypingEnv::post_analysis_no_rigid_aliases(self.tcx, caller.def_id());
                    let mut pending_callees: SmallVec<[Instance<'tcx>; 4]> = SmallVec::new();
                    for concrete_ty in candidate_tys {
                        let concrete_args = self.tcx.mk_args_from_iter(
                            std::iter::once(GenericArg::from(concrete_ty))
                                .chain(substs.iter().skip(1)),
                        );
                        let Some(callee) = crate::util::safe_resolve_instance(
                            self.tcx,
                            typing_env,
                            trait_method_did,
                            concrete_args,
                        )
                        .map(|inst| Self::unwrap_callable_instance(self.tcx, inst)) else {
                            continue;
                        };
                        if !self
                            .expansion_policy
                            .allows_closure_or_fn_target(self.tcx, callee.def_id())
                            || callee.args.has_non_region_param()
                            || !Self::is_user_item(self.tcx, callee)
                        {
                            continue;
                        }
                        let r_entry = self
                            .resolved_virtual_targets
                            .entry((caller, bb))
                            .or_default();
                        if !r_entry.contains(&callee) {
                            r_entry.push(callee);
                        }
                        self.bound_any_at_site
                            .insert((caller_ctx_id, caller_func, bb));
                        if self
                            .bound_indirect
                            .insert((caller_ctx_id, caller_func, bb, callee))
                        {
                            pending_callees.push(callee);
                        }
                    }
                    if pending_callees.is_empty() {
                        continue;
                    }
                    let (caller_ctx, pc) = {
                        let vc = &self.virtual_calls[vi];
                        (vc.caller_ctx.clone(), vc.pc.clone())
                    };
                    for callee in pending_callees {
                        let body = self.tcx.instance_mir(callee.def);
                        if body.source.promoted.is_some() {
                            continue;
                        }
                        let site = CallSite {
                            func: caller_func,
                            bb: pc.bb,
                        };
                        let callee_func = self.funcs.intern(callee);
                        // Do not tunnel single-callsite context at virtual dispatch sites.
                        let callee_ctx = self.select_callee_context(
                            callee,
                            callee_func,
                            caller_ctx.clone(),
                            site,
                            false,
                        );
                        self.bind_pending_callee(callee, callee_ctx.clone(), body.arg_count, &pc);
                        any_bound = true;
                        if !self.built.contains(&(callee, callee_ctx.clone())) {
                            new_targets.push_back((callee, callee_ctx));
                        }
                    }
                }
            }

            if !any_bound && new_targets.is_empty() {
                converged = true;
                break;
            }
            if !new_targets.is_empty() {
                self.build_queue(new_targets);
            }
            self.solve_incremental();
        }
        if !converged {
            log::warn!(
                "PTA indirect/virtual call fixed-point loop reached 16-round cap without converging"
            );
        }
    }

    /// Snapshot the live incremental solver state into an immutable [`PointsToResult`].
    pub fn snapshot_result(&mut self) -> PointsToResult {
        PointsToResult::new(self.solver.snapshot())
    }

    /// Solve the accumulated constraints and return an immutable [`PointsToResult`].
    ///
    /// Resolves indirect (`fn` ptr / closure) and virtual (`&dyn Trait` / `Box<dyn Trait>` /
    /// `Pin<Box<dyn Future>>`) call targets iteratively up to fixed point using the
    /// persistent incremental [`SolverState`]. Callers running an outer CallGraph+PTA
    /// expansion loop should invoke [`Self::finalize_unresolved_virtual_fallbacks`]
    /// (or [`Self::finalize_unresolved_virtual_fallbacks_in_place`]) once expansion
    /// converges.
    pub fn solve(&mut self) -> PointsToResult {
        self.solve_in_place();
        self.snapshot_result()
    }

    /// Apply conservative fallback (`apply_external_future_model` or `UnknownModel`)
    /// in place to any virtual or indirect call site that still has zero resolved
    /// targets after all CallGraph+PTA expansion rounds have converged.
    /// Returns `true` if any fallback constraints were added.
    pub fn finalize_unresolved_virtual_fallbacks_in_place(&mut self) -> bool {
        let mut added = false;
        let vcalls_final = self.virtual_calls.clone();
        for vc in vcalls_final {
            let key = (vc.caller_ctx_id, vc.caller_func, vc.pc.bb);
            if !self.bound_any_at_site.contains(&key) && self.virtual_fallback_applied.insert(key) {
                if !self.apply_external_future_model(vc.trait_method_did, &vc.pc) {
                    self.apply_unknown(vc.pc);
                }
                added = true;
            }
        }
        let icalls_final = self.indirect_calls.clone();
        for (_caller, caller_func, caller_ctx_id, _caller_ctx, pc) in icalls_final {
            let key = (caller_ctx_id, caller_func, pc.bb);
            if !self.bound_any_at_site.contains(&key) && self.virtual_fallback_applied.insert(key) {
                self.apply_unknown(pc);
                added = true;
            }
        }
        if added {
            self.solve_incremental();
        }
        added
    }

    /// Apply conservative fallback to any unresolved virtual/indirect call site
    /// and return `Some(updated_result)` if any fallback constraints were added.
    pub fn finalize_unresolved_virtual_fallbacks(&mut self) -> Option<PointsToResult> {
        self.finalize_unresolved_virtual_fallbacks_in_place()
            .then(|| self.snapshot_result())
    }

    fn build_value_flow_succ(&self) -> FxHashMap<LocId, FxHashSet<LocId>> {
        // Build the reverse value-flow graph lazily from the constraints and the
        // live solved relation:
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
                    for storage in self.solver.points_to(dst).iter() {
                        value_flow_succ.entry(src).or_default().insert(storage);
                    }
                }
                _ => {}
            }
        }
        value_flow_succ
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

    /// Zero-copy indirect callee resolution directly against the live solver state.
    pub fn resolve_indirect_callees_live(
        &self,
        caller: Instance<'tcx>,
        local: u32,
    ) -> Vec<Instance<'tcx>> {
        let mut out: Vec<Instance<'tcx>> = Vec::new();
        let mut seen: FxHashSet<Instance<'tcx>> = FxHashSet::default();
        for node in self.var_nodes(caller, local) {
            for pt in self.solver.points_to(node).iter() {
                let ck1 = self.arena.ci_key(pt);
                if let Some(&inst) = self.fn_targets.get(&ck1)
                    && seen.insert(inst)
                {
                    out.push(inst);
                }
                for pt2 in self.solver.points_to(pt).iter() {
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

    pub fn resolve_indirect_callees(
        &self,
        result: &PointsToResult,
        caller: Instance<'tcx>,
        local: u32,
    ) -> Vec<Instance<'tcx>> {
        let mut out: Vec<Instance<'tcx>> = Vec::new();
        let mut seen: FxHashSet<Instance<'tcx>> = FxHashSet::default();
        for node in self.var_nodes(caller, local) {
            for pt in result.points_to(node).iter() {
                let ck1 = self.arena.ci_key(pt);
                if let Some(&inst) = self.fn_targets.get(&ck1)
                    && seen.insert(inst)
                {
                    out.push(inst);
                }
                for pt2 in result.points_to(pt).iter() {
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

    /// Resolve concrete `impl` callees discovered for a trait-object virtual call
    /// at `(caller, bb)`.
    pub fn resolve_virtual_callees(
        &self,
        caller: Instance<'tcx>,
        bb: u32,
    ) -> Vec<Instance<'tcx>> {
        self.resolved_virtual_targets
            .get(&(caller, bb))
            .cloned()
            .unwrap_or_default()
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
            for pointee in result.points_to(node).iter() {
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

    /// Read-only access to the active crate expansion policy (shared with the
    /// adapter so frontend/export type predicates match PTA 100%).
    pub fn expansion_policy(&self) -> &CrateExpansionPolicy {
        &self.expansion_policy
    }

    /// Convert an interned `LocId` into its export-only `(CiBase, path)` key.
    pub fn export_obj_of_loc(&self, id: LocId) -> ExportObjKey {
        match *self.arena.loc(id) {
            AbstractLoc::Var {
                func, base, path, ..
            } => ExportObjKey {
                base: CiBase::Var { func, base },
                path: SmallVec::from_slice(self.arena.path(path)),
            },
            AbstractLoc::Heap { ctx, site, path } => ExportObjKey {
                base: CiBase::Heap { ctx, site },
                path: SmallVec::from_slice(self.arena.path(path)),
            },
            AbstractLoc::Global { def_index, path } => ExportObjKey {
                base: CiBase::Global { def_index },
                path: SmallVec::from_slice(self.arena.path(path)),
            },
        }
    }

    /// Read-only collapsed object set for a receiver carrying an arbitrary-depth
    /// access path (`Field`, `ConstIndex`, `Index`, `Deref`), an overflow flag
    /// (`truncated`), and an optional SSA call-site basic block (`site_bb`).
    ///
    /// Strictly `&self`: never mutates `LocArena`, so export results are 100%
    /// independent of key iteration order.
    pub fn collapsed_receiver_objects(
        &self,
        result: &PointsToResult,
        instance: Instance<'tcx>,
        local: u32,
        proj: &[ProjElem],
        truncated: bool,
        site_bb: Option<u32>,
    ) -> FxHashSet<ExportObjKey> {
        #[derive(Clone, PartialEq, Eq, Hash)]
        enum Node {
            Real(LocId),
            Virtual(ExportObjKey),
        }

        let mut keys = FxHashSet::default();
        let Some(func) = self.funcs.get_id(&instance) else {
            return keys;
        };

        let ssa_local = site_bb.and_then(|bb| self.ssa_term_ver.get(&(func, local, bb)).copied());
        let mut base_nodes: SmallVec<[LocId; 4]> = match ssa_local {
            Some(ver) => SmallVec::from_slice(self.arena.var_empty_locs(func, ver)),
            None => SmallVec::from_slice(self.arena.var_empty_locs(func, local)),
        };
        let mut base_pointees: Vec<LocId> = Vec::new();
        for &id in &base_nodes {
            base_pointees.extend(result.points_to(id).iter());
        }
        // If an SSA version has no resolved pointees (e.g. an uncalled function),
        // fall back to the original local so soundness is preserved.
        if ssa_local.is_some() && base_pointees.is_empty() {
            base_nodes = SmallVec::from_slice(self.arena.var_empty_locs(func, local));
            for &id in &base_nodes {
                base_pointees.extend(result.points_to(id).iter());
            }
        }

        if proj.is_empty() && !truncated {
            for &id in &base_nodes {
                keys.insert(self.export_obj_of_loc(id));
                if base_pointees.is_empty() && result.points_to(id).is_empty() {
                    for ck in self.stored_into(id) {
                        keys.insert(self.export_obj_of_cikey(ck));
                    }
                }
            }
            for &p in &base_pointees {
                keys.insert(self.export_obj_of_loc(p));
            }
            return keys;
        }

        let node_depth = |n: &Node| -> usize {
            match n {
                Node::Real(loc) => match *self.arena.loc(*loc) {
                    AbstractLoc::Var { path, .. }
                    | AbstractLoc::Heap { path, .. }
                    | AbstractLoc::Global { path, .. } => self.arena.path(path).len(),
                },
                Node::Virtual(vk) => vk.path.len(),
            }
        };

        #[derive(Clone, PartialEq, Eq, Hash)]
        enum SubNode {
            Real(LocId),
            /// Real arena origin plus accumulated projection steps not yet found
            /// as an interned intermediate `LocId`. Every subsequent step re-probes
            /// `arena.get_projected(origin, &suffix)` so multi-field terminals
            /// (e.g. `O.0.1` when `O.0` was never separately interned) upgrade back
            /// to `SubNode::Real(O.0.1)`.
            Pending {
                origin: LocId,
                suffix: SmallVec<[ProjElem; 8]>,
            },
            Virtual(ExportObjKey),
        }

        let extend_virtual = |n: &ExportObjKey, elem: ProjElem| -> ExportObjKey {
            let mut obj = n.clone();
            obj.path.push(elem);
            obj
        };

        let materialize_pending = |origin: LocId, suffix: &[ProjElem]| -> ExportObjKey {
            let mut obj = self.export_obj_of_loc(origin);
            obj.path.extend_from_slice(suffix);
            obj
        };

        // Advance a frontier across a contiguous non-`Deref` projection chunk,
        // matching `LocArena::project`'s associative `FIELD_DEPTH_CAP` rule.
        let apply_chunk = |frontier: &[Node],
                           chunk: &[ProjElem],
                           allow_virtual: bool|
         -> (Vec<Node>, Vec<Node>) {
            let mut out_primary: Vec<Node> = Vec::new();
            let mut seen_primary: FxHashSet<Node> = FxHashSet::default();
            let mut out_wild: Vec<Node> = Vec::new();
            let mut seen_wild: FxHashSet<Node> = FxHashSet::default();

            for start in frontier {
                if chunk.is_empty() {
                    if seen_primary.insert(start.clone()) {
                        out_primary.push(start.clone());
                    }
                    continue;
                }
                // Match `LocArena::project`: associatively truncate at `FIELD_DEPTH_CAP`
                // rather than discarding the entire chunk.
                let take_len = FIELD_DEPTH_CAP
                    .saturating_sub(node_depth(start))
                    .min(chunk.len());
                if take_len == 0 {
                    if seen_primary.insert(start.clone()) {
                        out_primary.push(start.clone());
                    }
                    continue;
                }
                let eff_chunk = &chunk[..take_len];

                let init = match start {
                    Node::Real(loc) => SubNode::Real(*loc),
                    Node::Virtual(vk) => SubNode::Virtual(vk.clone()),
                };
                let mut sub_primary: Vec<SubNode> = vec![init];
                let mut sub_wild: Vec<SubNode> = Vec::new();

                for &elem in eff_chunk {
                    let mut next_primary: Vec<SubNode> = Vec::new();
                    let mut seen_sp: FxHashSet<SubNode> = FxHashSet::default();
                    let mut next_wild: Vec<SubNode> = Vec::new();
                    let mut seen_sw: FxHashSet<SubNode> = FxHashSet::default();

                    let mut push_p = |n: SubNode| {
                        if seen_sp.insert(n.clone()) {
                            next_primary.push(n);
                        }
                    };
                    let mut push_w = |n: SubNode| {
                        if seen_sw.insert(n.clone()) {
                            next_wild.push(n);
                        }
                    };

                    for cur in &sub_primary {
                        match (cur, elem) {
                            (SubNode::Real(loc), ProjElem::Field(f)) => {
                                if let Some(p) =
                                    self.arena.get_projected(*loc, &[ProjElem::Field(f)])
                                {
                                    push_p(SubNode::Real(p));
                                } else {
                                    let mut suffix = SmallVec::new();
                                    suffix.push(ProjElem::Field(f));
                                    push_p(SubNode::Pending {
                                        origin: *loc,
                                        suffix,
                                    });
                                }
                            }
                            (SubNode::Pending { origin, suffix }, ProjElem::Field(f)) => {
                                let mut next_suffix = suffix.clone();
                                next_suffix.push(ProjElem::Field(f));
                                if let Some(p) = self.arena.get_projected(*origin, &next_suffix) {
                                    push_p(SubNode::Real(p));
                                } else {
                                    push_p(SubNode::Pending {
                                        origin: *origin,
                                        suffix: next_suffix,
                                    });
                                }
                            }
                            (SubNode::Virtual(vk), ProjElem::Field(f)) if allow_virtual => {
                                push_p(SubNode::Virtual(extend_virtual(vk, ProjElem::Field(f))));
                            }
                            (SubNode::Real(loc), ProjElem::ConstIndex(k)) => {
                                let exact =
                                    self.arena.get_projected(*loc, &[ProjElem::ConstIndex(k)]);
                                let wild = self.arena.get_projected(*loc, &[ProjElem::Index]);
                                if let Some(p) = exact {
                                    push_p(SubNode::Real(p));
                                    if let Some(wp) = wild {
                                        push_w(SubNode::Real(wp));
                                    } else {
                                        let mut ws = SmallVec::new();
                                        ws.push(ProjElem::Index);
                                        push_w(SubNode::Pending {
                                            origin: *loc,
                                            suffix: ws,
                                        });
                                    }
                                } else if let Some(wp) = wild {
                                    // Array elements live strictly under wildcard `O[*]`.
                                    push_p(SubNode::Real(wp));
                                } else {
                                    let mut es = SmallVec::new();
                                    es.push(ProjElem::ConstIndex(k));
                                    push_p(SubNode::Pending {
                                        origin: *loc,
                                        suffix: es,
                                    });
                                    let mut ws = SmallVec::new();
                                    ws.push(ProjElem::Index);
                                    push_w(SubNode::Pending {
                                        origin: *loc,
                                        suffix: ws,
                                    });
                                }
                            }
                            (SubNode::Pending { origin, suffix }, ProjElem::ConstIndex(k)) => {
                                let mut es = suffix.clone();
                                es.push(ProjElem::ConstIndex(k));
                                let mut ws = suffix.clone();
                                ws.push(ProjElem::Index);
                                let exact = self.arena.get_projected(*origin, &es);
                                let wild = self.arena.get_projected(*origin, &ws);
                                if let Some(p) = exact {
                                    push_p(SubNode::Real(p));
                                    if let Some(wp) = wild {
                                        push_w(SubNode::Real(wp));
                                    } else {
                                        push_w(SubNode::Pending {
                                            origin: *origin,
                                            suffix: ws,
                                        });
                                    }
                                } else if let Some(wp) = wild {
                                    push_p(SubNode::Real(wp));
                                } else {
                                    push_p(SubNode::Pending {
                                        origin: *origin,
                                        suffix: es,
                                    });
                                    push_w(SubNode::Pending {
                                        origin: *origin,
                                        suffix: ws,
                                    });
                                }
                            }
                            (SubNode::Virtual(vk), ProjElem::ConstIndex(k)) if allow_virtual => {
                                push_p(SubNode::Virtual(extend_virtual(
                                    vk,
                                    ProjElem::ConstIndex(k),
                                )));
                            }
                            (SubNode::Real(loc), ProjElem::Index) => {
                                if let Some(wp) = self.arena.get_projected(*loc, &[ProjElem::Index])
                                {
                                    push_p(SubNode::Real(wp));
                                } else {
                                    let mut ws = SmallVec::new();
                                    ws.push(ProjElem::Index);
                                    push_p(SubNode::Pending {
                                        origin: *loc,
                                        suffix: ws,
                                    });
                                }
                                for &child in self.arena.const_index_children(*loc) {
                                    push_p(SubNode::Real(child));
                                }
                            }
                            (SubNode::Pending { origin, suffix }, ProjElem::Index) => {
                                let mut ws = suffix.clone();
                                ws.push(ProjElem::Index);
                                if let Some(wp) = self.arena.get_projected(*origin, &ws) {
                                    push_p(SubNode::Real(wp));
                                } else {
                                    push_p(SubNode::Pending {
                                        origin: *origin,
                                        suffix: ws,
                                    });
                                }
                            }
                            (SubNode::Virtual(vk), ProjElem::Index) if allow_virtual => {
                                push_p(SubNode::Virtual(extend_virtual(vk, ProjElem::Index)));
                            }
                            _ => {}
                        }
                    }

                    // Advance wildcard siblings (both `Real` and `Pending`) so
                    // multi-field paths under `O[*]` (e.g. `O[*].0.1`) recover
                    // their real interned `LocId`s cleanly.
                    for cur in &sub_wild {
                        match (cur, elem) {
                            (SubNode::Real(loc), ProjElem::Field(f)) => {
                                if let Some(p) =
                                    self.arena.get_projected(*loc, &[ProjElem::Field(f)])
                                {
                                    push_w(SubNode::Real(p));
                                } else {
                                    let mut suffix = SmallVec::new();
                                    suffix.push(ProjElem::Field(f));
                                    push_w(SubNode::Pending {
                                        origin: *loc,
                                        suffix,
                                    });
                                }
                            }
                            (SubNode::Pending { origin, suffix }, ProjElem::Field(f)) => {
                                let mut next_suffix = suffix.clone();
                                next_suffix.push(ProjElem::Field(f));
                                if let Some(p) = self.arena.get_projected(*origin, &next_suffix) {
                                    push_w(SubNode::Real(p));
                                } else {
                                    push_w(SubNode::Pending {
                                        origin: *origin,
                                        suffix: next_suffix,
                                    });
                                }
                            }
                            (SubNode::Real(loc), ProjElem::ConstIndex(k)) => {
                                if let Some(p) =
                                    self.arena.get_projected(*loc, &[ProjElem::ConstIndex(k)])
                                {
                                    push_w(SubNode::Real(p));
                                } else {
                                    let mut es = SmallVec::new();
                                    es.push(ProjElem::ConstIndex(k));
                                    push_w(SubNode::Pending {
                                        origin: *loc,
                                        suffix: es,
                                    });
                                }
                                if let Some(wp) = self.arena.get_projected(*loc, &[ProjElem::Index])
                                {
                                    push_w(SubNode::Real(wp));
                                } else {
                                    let mut ws = SmallVec::new();
                                    ws.push(ProjElem::Index);
                                    push_w(SubNode::Pending {
                                        origin: *loc,
                                        suffix: ws,
                                    });
                                }
                            }
                            (SubNode::Pending { origin, suffix }, ProjElem::ConstIndex(k)) => {
                                let mut es = suffix.clone();
                                es.push(ProjElem::ConstIndex(k));
                                if let Some(p) = self.arena.get_projected(*origin, &es) {
                                    push_w(SubNode::Real(p));
                                } else {
                                    push_w(SubNode::Pending {
                                        origin: *origin,
                                        suffix: es,
                                    });
                                }
                                let mut ws = suffix.clone();
                                ws.push(ProjElem::Index);
                                if let Some(wp) = self.arena.get_projected(*origin, &ws) {
                                    push_w(SubNode::Real(wp));
                                } else {
                                    push_w(SubNode::Pending {
                                        origin: *origin,
                                        suffix: ws,
                                    });
                                }
                            }
                            (SubNode::Real(loc), ProjElem::Index) => {
                                if let Some(wp) = self.arena.get_projected(*loc, &[ProjElem::Index])
                                {
                                    push_w(SubNode::Real(wp));
                                } else {
                                    let mut ws = SmallVec::new();
                                    ws.push(ProjElem::Index);
                                    push_w(SubNode::Pending {
                                        origin: *loc,
                                        suffix: ws,
                                    });
                                }
                                for &child in self.arena.const_index_children(*loc) {
                                    push_w(SubNode::Real(child));
                                }
                            }
                            (SubNode::Pending { origin, suffix }, ProjElem::Index) => {
                                let mut ws = suffix.clone();
                                ws.push(ProjElem::Index);
                                if let Some(wp) = self.arena.get_projected(*origin, &ws) {
                                    push_w(SubNode::Real(wp));
                                } else {
                                    push_w(SubNode::Pending {
                                        origin: *origin,
                                        suffix: ws,
                                    });
                                }
                            }
                            _ => {}
                        }
                    }

                    sub_primary = next_primary;
                    sub_wild = next_wild;
                }

                let has_real_primary = sub_primary.iter().any(|n| matches!(n, SubNode::Real(_)));
                for n in sub_primary {
                    let resolved = match n {
                        SubNode::Real(loc) => Some(Node::Real(loc)),
                        SubNode::Pending { origin, suffix } if allow_virtual => {
                            Some(Node::Virtual(materialize_pending(origin, &suffix)))
                        }
                        SubNode::Virtual(vk) if allow_virtual => Some(Node::Virtual(vk)),
                        _ => None,
                    };
                    if let Some(rn) = resolved
                        && seen_primary.insert(rn.clone())
                    {
                        out_primary.push(rn);
                    }
                }
                for n in sub_wild {
                    if let SubNode::Real(loc) = n {
                        let rn = Node::Real(loc);
                        if !has_real_primary {
                            // Non-const-indexable array: `O[*].field` IS the canonical slot.
                            if seen_primary.insert(rn.clone()) {
                                out_primary.push(rn);
                            }
                        } else if seen_wild.insert(rn.clone()) {
                            out_wild.push(rn);
                        }
                    }
                }
            }
            (out_primary, out_wild)
        };

        let apply_deref = |frontier: &[Node]| -> Vec<Node> {
            let mut next = Vec::new();
            let mut seen = FxHashSet::default();
            for n in frontier {
                if let Node::Real(loc) = n {
                    for pt in result.points_to(*loc).iter() {
                        let pn = Node::Real(pt);
                        if seen.insert(pn.clone()) {
                            next.push(pn);
                        }
                    }
                }
            }
            next
        };

        // Split `proj` into non-`Deref` chunks separated by explicit `ProjElem::Deref` steps.
        let mut chunks: SmallVec<[&[ProjElem]; 4]> = SmallVec::new();
        let mut start_idx = 0usize;
        for (i, elem) in proj.iter().enumerate() {
            if matches!(elem, ProjElem::Deref) {
                chunks.push(&proj[start_idx..i]);
                start_idx = i + 1;
            }
        }
        chunks.push(&proj[start_idx..]);

        let mut direct_frontier: Vec<Node> = base_nodes.iter().copied().map(Node::Real).collect();
        let mut deref_frontier: Vec<Node> = base_pointees.iter().copied().map(Node::Real).collect();
        let mut direct_wildcards: Vec<Node> = Vec::new();
        let mut deref_wildcards: Vec<Node> = Vec::new();
        let allow_direct_virtual = base_pointees.is_empty();

        for (ci, &chunk) in chunks.iter().enumerate() {
            let is_last = ci + 1 == chunks.len();
            let (next_d, wc_d) = apply_chunk(&direct_frontier, chunk, allow_direct_virtual);
            let (next_p, wc_p) = apply_chunk(&deref_frontier, chunk, true);
            if !is_last {
                // Crossing an explicit `ProjElem::Deref` follows solved pointees
                // from both primary nodes and wildcard sibling nodes.
                let mut d_in = next_d;
                d_in.extend(wc_d);
                let mut p_in = next_p;
                p_in.extend(wc_p);
                direct_frontier = apply_deref(&d_in);
                deref_frontier = apply_deref(&p_in);
            } else {
                direct_frontier = next_d;
                deref_frontier = next_p;
                direct_wildcards = wc_d;
                deref_wildcards = wc_p;
            }
        }

        let mut truncated_prefixes: Vec<ExportObjKey> = Vec::new();
        let mut emit_node = |n: Node, emit_self: bool| match n {
            Node::Real(loc) => {
                let obj = self.export_obj_of_loc(loc);
                if truncated {
                    truncated_prefixes.push(obj.clone());
                }
                if emit_self {
                    keys.insert(obj);
                }
                for pt in result.points_to(loc).iter() {
                    let pt_obj = self.export_obj_of_loc(pt);
                    if truncated {
                        truncated_prefixes.push(pt_obj.clone());
                    }
                    keys.insert(pt_obj);
                }
            }
            Node::Virtual(vk) => {
                if truncated {
                    truncated_prefixes.push(vk.clone());
                }
                if emit_self {
                    keys.insert(vk);
                }
            }
        };

        for n in direct_frontier {
            emit_node(n, true);
        }
        for n in direct_wildcards {
            emit_node(n, false);
        }
        for n in deref_frontier {
            emit_node(n, true);
        }
        for n in deref_wildcards {
            emit_node(n, false);
        }

        // Honor `AliasPath` truncation (`ALIAS_PATH_CAP` stores at most 15
        // concrete projections + `AliasProj::Truncated`, whereas `LocArena`
        // interns up to `FIELD_DEPTH_CAP = 16` projections): expand every final
        // frontier prefix to all overlapping deeper/depth-16 `LocArena`
        // descendants and their solved pointees.
        if truncated && !truncated_prefixes.is_empty() {
            expand_truncated_arena_descendants(&self.arena, result, &truncated_prefixes, &mut keys);
        }

        keys
    }

    fn export_obj_of_cikey(&self, ck: CiKey) -> ExportObjKey {
        match ck {
            CiKey::Var { func, base, path } => ExportObjKey {
                base: CiBase::Var { func, base },
                path: SmallVec::from_slice(self.arena.path(path)),
            },
            CiKey::Heap { ctx, site, path } => ExportObjKey {
                base: CiBase::Heap { ctx, site },
                path: SmallVec::from_slice(self.arena.path(path)),
            },
            CiKey::Global { def_index, path } => ExportObjKey {
                base: CiBase::Global { def_index },
                path: SmallVec::from_slice(self.arena.path(path)),
            },
        }
    }

    /// Summary `ExportObjKey`s derived from loop allocations and indexed container elements.
    pub fn compute_summary_objects(&self, result: &PointsToResult) -> FxHashSet<ExportObjKey> {
        let mut out = FxHashSet::default();
        for &loc in &self.summary_nodes {
            out.insert(self.export_obj_of_loc(loc));
            for pt in result.points_to(loc).iter() {
                out.insert(self.export_obj_of_loc(pt));
            }
        }
        out
    }

    /// Locations a value at `start` (transitively, through copies/moves) is
    /// stored into, collapsed to context-insensitive keys. Backed by lazily
    /// constructed [`Self::value_flow_succ`]; ownership-insensitive (moves == copies).
    fn stored_into(&self, start: LocId) -> FxHashSet<CiKey> {
        let succ_map = self
            .value_flow_succ
            .get_or_init(|| self.build_value_flow_succ());
        let mut keys = FxHashSet::default();
        let mut visited = FxHashSet::default();
        let mut stack = vec![start];
        visited.insert(start);
        while let Some(n) = stack.pop() {
            if let Some(succs) = succ_map.get(&n) {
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

    /// Render the live solved points-to relation directly from the incremental
    /// solver without snapshotting/cloning `Vec<PtsSet>`.
    pub fn format_report_live(&self) -> String {
        let entries: Vec<(LocId, &super::solver::PtsSet)> =
            self.solver.iter_non_empty().collect();
        self.format_report_entries(&entries)
    }

    /// Render the solved points-to relation as a deterministic, human-readable
    /// report. Used for differential comparison against the legacy engine.
    pub fn format_report(&self, result: &PointsToResult) -> String {
        let entries: Vec<(LocId, &super::solver::PtsSet)> =
            result.raw().iter_non_empty().collect();
        self.format_report_entries(&entries)
    }

    fn format_report_entries(&self, entries: &[(LocId, &super::solver::PtsSet)]) -> String {
        let mut out = String::from("=== PTA Points-To Report (new engine) ===\n");
        out.push_str(&format!("total-locs: {}\n", self.arena.loc_count()));
        out.push_str(&format!("total-constraints: {}\n", self.constraints.len()));
        out.push_str(&format!("nodes-with-pointees: {}\n", entries.len()));
        for (node, pointees) in entries {
            let lhs = self.fmt_loc(*node);
            let rhs: Vec<String> = pointees.iter().map(|p| self.fmt_loc(p)).collect();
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
                ProjElem::ConstIndex(i) => s.push_str(&format!("[{}]", i)),
            }
        }
        s
    }
}

/// Peel wrapper layers around a `Future::poll` receiver `Self` type to check
/// whether it wraps a type-erased `dyn Future` (e.g. `Pin<Box<dyn Future>>`,
/// `Box<dyn Future>`, `Pin<&mut dyn Future>`, `&mut dyn Future`).
///
/// Returns `(erased_dyn_ty, extra_derefs)` where `extra_derefs` counts pointer/box
/// indirections inside `Self` (excluding zero-deref `Pin` wrappers).
fn peel_future_self_to_dyn<'tcx>(tcx: TyCtxt<'tcx>, mut ty: Ty<'tcx>) -> Option<(Ty<'tcx>, u8)> {
    let mut extra_derefs = 0u8;
    for _ in 0..8 {
        match *ty.kind() {
            rustc_middle::ty::TyKind::Dynamic(..) => {
                return Some((tcx.erase_and_anonymize_regions(ty), extra_derefs));
            }
            rustc_middle::ty::TyKind::Ref(_, inner, _)
            | rustc_middle::ty::TyKind::RawPtr(inner, _) => {
                extra_derefs = extra_derefs.saturating_add(1);
                ty = inner;
            }
            rustc_middle::ty::TyKind::Adt(adt, args) => {
                let p = tcx.def_path_str(adt.did());
                let inner = args.types().next()?;
                if p == "core::pin::Pin" || p == "std::pin::Pin" {
                    ty = inner;
                } else if p == "alloc::boxed::Box" || p == "std::boxed::Box" {
                    extra_derefs = extra_derefs.saturating_add(1);
                    ty = inner;
                } else {
                    return None;
                }
            }
            _ => return None,
        }
    }
    None
}

/// Checks whether a coerced trait-object type (`dyn Principal`) is compatible
/// with a virtual call to an associated method of `call_trait_did` (either exact
/// principal trait match with matching erased type arguments, or `call_trait_did`
/// is a supertrait of `Principal`, supporting trait upcasting `dyn Sub -> dyn Super`).
fn dyn_ty_compatible_with_trait<'tcx>(
    tcx: TyCtxt<'tcx>,
    dyn_ty: Ty<'tcx>,
    call_trait_did: DefId,
    call_substs: GenericArgs<'tcx>,
) -> bool {
    let rustc_middle::ty::TyKind::Dynamic(preds, _) = dyn_ty.kind() else {
        return false;
    };
    let Some(principal) = preds.principal() else {
        return false;
    };
    let principal_did = principal.def_id();
    if principal_did == call_trait_did {
        // Erase higher-ranked bound regions (`dyn for<'a> Fn(&'a T)`) before comparing
        // non-Self trait type and const arguments (`dyn Handler<u32>` vs `dyn Handler<String>`).
        let trait_generics = tcx.generics_of(call_trait_did);
        let trait_param_count = trait_generics.own_params.len();
        let dyn_erased = tcx.instantiate_bound_regions_with_erased(principal);
        for (d_arg, c_arg) in dyn_erased
            .args
            .iter()
            .zip(call_substs.iter().skip(1).take(trait_param_count.saturating_sub(1)))
        {
            if let (Some(dt), Some(ct)) = (d_arg.as_type(), c_arg.as_type()) {
                let dt_e = tcx.erase_and_anonymize_regions(dt);
                let ct_e = tcx.erase_and_anonymize_regions(ct);
                if dt_e != ct_e {
                    return false;
                }
            }
            if let (Some(dc), Some(cc)) = (d_arg.as_const(), c_arg.as_const())
                && dc != cc
            {
                return false;
            }
        }
        return true;
    }
    // Supertrait walk (BFS over `tcx.explicit_super_clauses_of`) for trait upcasting.
    let mut visited: FxHashSet<DefId> = FxHashSet::default();
    let mut queue: VecDeque<DefId> = VecDeque::new();
    visited.insert(principal_did);
    queue.push_back(principal_did);
    while let Some(cur) = queue.pop_front() {
        for (clause, _) in tcx.explicit_super_clauses_of(cur).skip_binder() {
            if let rustc_middle::ty::ClauseKind::Trait(tr) = clause.kind().skip_binder() {
                let sup_did = tr.def_id();
                if sup_did == call_trait_did {
                    return true;
                }
                if visited.insert(sup_did) {
                    queue.push_back(sup_did);
                }
            }
        }
    }
    false
}

/// Compute `(bind_env_from_arg0, start_param, arg_shift)` for binding caller
/// `PendingCall::args` to callee MIR locals `_1..=arg_count`:
///
/// - **Non-capturing closure coerced to `fn(...)`** (`is_closure && !is_coroutine
///   && is_fn_ptr_call`): the indirect caller passes only user arguments
///   `[a0, a1, ...]` with NO closure-env argument, while closure MIR still
///   reserves `_1` for the zero-sized env and `_2, _3, ...` for user arguments.
///   Returns `(false, 2, 2)` so `_1` is skipped and `_i` binds to `args[i - 2]`.
/// - **Direct / `Fn*`-trait / spawn closure or coroutine call** (`is_closure
///   && arg_count >= 1`): `args[0]` carries the environment for `_1` (or `_1.0`
///   for coroutines) and `args[1..]` bind `_2..`. Returns `(true, 2, 1)`.
/// - **Ordinary function**: `args[0..]` bind `_1..`. Returns `(false, 1, 1)`.
#[inline]
pub(crate) fn callee_param_binding_layout(
    is_closure: bool,
    is_coroutine: bool,
    is_fn_ptr_call: bool,
    arg_count: usize,
) -> (bool, usize, usize) {
    if is_closure && !is_coroutine && is_fn_ptr_call {
        (false, 2, 2)
    } else if is_closure && arg_count >= 1 {
        (true, 2, 1)
    } else {
        (false, 1, 1)
    }
}

#[inline]
fn proj_elem_overlaps(a: ProjElem, b: ProjElem) -> bool {
    match (a, b) {
        (x, y) if x == y => true,
        (ProjElem::Index, ProjElem::ConstIndex(_))
        | (ProjElem::ConstIndex(_), ProjElem::Index) => true,
        _ => false,
    }
}

#[inline]
fn export_obj_from_arena(arena: &LocArena, id: LocId) -> ExportObjKey {
    match *arena.loc(id) {
        AbstractLoc::Var {
            func, base, path, ..
        } => ExportObjKey {
            base: CiBase::Var { func, base },
            path: SmallVec::from_slice(arena.path(path)),
        },
        AbstractLoc::Heap { ctx, site, path } => ExportObjKey {
            base: CiBase::Heap { ctx, site },
            path: SmallVec::from_slice(arena.path(path)),
        },
        AbstractLoc::Global { def_index, path } => ExportObjKey {
            base: CiBase::Global { def_index },
            path: SmallVec::from_slice(arena.path(path)),
        },
    }
}

/// Read-only expansion of truncated `AliasPath` frontier prefixes against all
/// interned `LocArena` locations: any arena location on the same `CiBase` whose
/// path extends a truncated prefix (matching overlapping `Index`/`ConstIndex`
/// wildcards) is added to `out_keys` together with all of its solved pointees.
pub(crate) fn expand_truncated_arena_descendants(
    arena: &LocArena,
    result: &PointsToResult,
    truncated_prefixes: &[ExportObjKey],
    out_keys: &mut FxHashSet<ExportObjKey>,
) {
    let mut by_base: FxHashMap<CiBase, SmallVec<[&[ProjElem]; 4]>> = FxHashMap::default();
    for obj in truncated_prefixes {
        by_base
            .entry(obj.base)
            .or_default()
            .push(obj.path.as_slice());
    }
    if by_base.is_empty() {
        return;
    }
    for (loc_id, loc) in arena.iter_locs() {
        let (cand_base, cand_path_id) = match *loc {
            AbstractLoc::Var {
                func, base, path, ..
            } => (CiBase::Var { func, base }, path),
            AbstractLoc::Heap { ctx, site, path } => (CiBase::Heap { ctx, site }, path),
            AbstractLoc::Global { def_index, path } => (CiBase::Global { def_index }, path),
        };
        let Some(prefixes) = by_base.get(&cand_base) else {
            continue;
        };
        let cand_path = arena.path(cand_path_id);
        let matches_prefix = prefixes.iter().any(|pre| {
            cand_path.len() >= pre.len()
                && pre
                    .iter()
                    .zip(cand_path.iter())
                    .all(|(&a, &b)| proj_elem_overlaps(a, b))
        });
        if matches_prefix {
            out_keys.insert(export_obj_from_arena(arena, loc_id));
            for pt in result.points_to(loc_id).iter() {
                out_keys.insert(export_obj_from_arena(arena, pt));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::memory::pta::solver::Solver;

    #[test]
    fn callee_param_binding_layout_handles_fn_ptr_coerced_closures() {
        // Ordinary function: _1 <- args[0], _2 <- args[1].
        assert_eq!(callee_param_binding_layout(false, false, false, 2), (false, 1, 1));
        assert_eq!(callee_param_binding_layout(false, false, true, 2), (false, 1, 1));
        // Direct / Fn-trait closure call: _1 <- env (args[0]), _2 <- args[1].
        assert_eq!(callee_param_binding_layout(true, false, false, 3), (true, 2, 1));
        // Coroutine poll/spawn: _1.0 <- env (args[0]), _2 <- args[1].
        assert_eq!(callee_param_binding_layout(true, true, false, 2), (true, 2, 1));
        // Non-capturing closure coerced to `fn(A, B)`: NO env arg; skip _1,
        // bind _2 <- args[0] and _3 <- args[1] (`arg_shift = 2`)!
        assert_eq!(callee_param_binding_layout(true, false, true, 3), (false, 2, 2));
    }

    #[test]
    fn truncated_depth15_prefix_expands_to_depth16_arena_descendants_and_pointees() {
        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let root = arena.heap(AllocSite { func: 0, bb: 0, idx: 1 }, empty);
        let target_lock = arena.heap(AllocSite { func: 0, bb: 1, idx: 1 }, empty);
        let other_root = arena.heap(AllocSite { func: 0, bb: 2, idx: 1 }, empty);

        // Depth-15 prefix: 15x Field(0).
        let mut p15 = empty;
        for _ in 0..15 {
            p15 = arena.extend_path(p15, ProjElem::Field(0));
        }
        // Depth-16 child under p15: 15x Field(0) + Field(1), pointing to `target_lock`.
        let p16 = arena.extend_path(p15, ProjElem::Field(1));
        let loc_p15 = arena.project(root, p15).unwrap();
        let loc_p16 = arena.project(root, p16).unwrap();

        // Sibling path that diverges at step 0 (`Field(9)`): must NOT match.
        let sibling_path = arena.extend_path(empty, ProjElem::Field(9));
        let loc_sibling = arena.project(root, sibling_path).unwrap();
        let loc_other_base = arena.project(other_root, p16).unwrap();

        let mut cs = ConstraintSet::default();
        cs.add(Constraint::AddressOf {
            dst: loc_p16,
            obj: target_lock,
        });
        let result = PointsToResult::new(Solver::new(arena.loc_count()).solve(&cs, &mut arena));

        let pre15 = export_obj_from_arena(&arena, loc_p15);
        let mut out = FxHashSet::default();
        expand_truncated_arena_descendants(&arena, &result, &[pre15], &mut out);

        assert!(out.contains(&export_obj_from_arena(&arena, loc_p16)));
        assert!(out.contains(&export_obj_from_arena(&arena, target_lock)));
        assert!(!out.contains(&export_obj_from_arena(&arena, loc_sibling)));
        assert!(!out.contains(&export_obj_from_arena(&arena, loc_other_base)));
    }
}
