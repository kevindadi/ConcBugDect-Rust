//! MIR → Andersen inclusion-constraint translation.
//!
//! # Architecture & Key Invariants
//!
//! - **Field-sensitive place walking ([`PlaceWalk`])**: `Field` / `Index` /
//!   `ConstIndex` projections become `Constraint::Offset` edges that append to
//!   an abstract object's access path within the *same* object, while `Deref`
//!   follows a pointer via `Constraint::Load` and is NEVER baked into a path.
//! - **Intra-procedural SSA renaming ([`SsaPlan`])**: Non-address-taken
//!   multi-definition `Ref`/`RawPtr` locals receive flow-sensitive SSA
//!   versions across branches, loops, and call-unwind edges while preserving
//!   pure-sink copies back to the original local for flow-insensitive queries.
//! - **Uniform 2-hop container seeding for `static`/`const` items**:
//!   `static_ref_global`, `ThreadLocalRef`, and by-value `const` container
//!   assignments seed 2-hop sync/cell/collection containers (`OnceLock`,
//!   `OnceCell`, `RefCell`, `Cell`, `UnsafeCell`, `Mutex`, `RwLock`,
//!   `LazyLock`, `LazyCell`, `Vec`, `HashMap`, etc.) with a synthetic inner
//!   object (`Global(key | (depth << 56))` for statics, fresh `AllocSite` for
//!   by-value consts) so CTFE-initialized containers obey the exact same 2-hop
//!   invariant as runtime `::new()` constructors without self-corruption.
//! - **Prefix-inclusive aggregate field propagation**: Composite values
//!   (`struct`, `enum`, `tuple`, fixed-size `[T; N]`) stored into, loaded
//!   from, or swapped through pointer/container/cell slots emit prefix-inclusive
//!   `Offset` + `Store`/`Load` constraints via shared rustc-free helpers
//!   driven by [`super::model::AggregateSpec`] and `Option::{take, replace}`.
//! - **User trait-impl resolution before `ModelRegistry`**: Trait calls
//!   (`Index`, `Deref`, `Clone`, `Iterator`, etc.) whose `DefId` lives in
//!   `core`/`std` first resolve their concrete impl via `safe_resolve_instance`;
//!   if the concrete impl is an analyzable user body, `ModelRegistry` is
//!   bypassed so user MIR runs directly.
//! - **Callback queueing & combinator payloads**: Closure, coroutine, and
//!   non-expanded `FnDef` callbacks passed to spawn/init/combinator APIs are
//!   queued with their exact receiver payload (`_2` for closures, `_1` for
//!   `FnDef`), including `Option/Result::{map, and_then, map_or, map_or_else}`,
//!   `RefCell::replace_with`, `AtomicPtr::fetch_update`, `Guard/Ref::map`, and
//!   `Condvar::wait_while`.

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
use super::loc::{AllocSite, CONST_INDEX_CAP, ContextId, FieldPath, LocArena, LocId, ProjElem};
use super::model::{
    AggregateLoadDst, AggregateSlot, AggregateSpec, AggregateStoreSrc, CallNodes, ModelRegistry,
};
use super::typeutil::{
    LeafFieldCache, const_indexable_array_len, is_pure_scalar_ty, is_transparent_wrapper_adt_path,
    leaf_field_paths_cached,
};
use crate::frontend::coroutine_layout::resolve_coroutine_saved_field;
use crate::frontend::crate_scope::CrateExpansionPolicy;
use crate::memory::ownership;

/// Bit shift into `Global::def_index` reserved for deterministic synthetic
/// inner-storage objects of CTFE-evaluated `static`/`const` 2-hop containers
/// (bits 56..60 are disjoint from `alloc_id`, `ThreadLocalRef` bit 61,
/// promoted bit 62, and `fn_item_global` bit 63).
const GLOBAL_INNER_DEPTH_SHIFT: u32 = 56;

/// Mask clearing the 4-bit synthetic inner-depth tag in `Global::def_index`.
const GLOBAL_INNER_DEPTH_MASK: u64 = 0x0Fu64 << GLOBAL_INNER_DEPTH_SHIFT;

/// Maximum nested static 2-hop container depth seeded per global item (e.g.
/// `static S: Mutex<RefCell<Vec<T>>>`).
const MAX_STATIC_CONTAINER_NESTING: u8 = 4;

/// Maximum structural recursion depth when locating 2-hop containers inside a
/// `static`/`const` struct, tuple, enum, or array.
const MAX_STATIC_CONTAINER_WALK_DEPTH: usize = 8;

/// Returns `true` for standard-library / sync-crate ADTs modeled as 2-hop
/// containers (`pts(V_container) = { H_container }`, inner value stored inside
/// `H_container`). Excludes 1-hop primitives such as `AtomicPtr` (whose stored
/// pointer lives directly in `V_atomic`) and value-only sync primitives
/// (`Semaphore`, `Barrier`, `Condvar`, `Notify`).
#[inline]
pub(crate) fn is_two_hop_container_adt_path(path: &str) -> bool {
    let is_known_crate = path.starts_with("std::")
        || path.starts_with("core::")
        || path.starts_with("alloc::")
        || path.starts_with("parking_lot::")
        || path.starts_with("lock_api::")
        || path.starts_with("spin::")
        || path.starts_with("tokio::sync::")
        || path.starts_with("once_cell::")
        || path.starts_with("hashbrown::");
    if !is_known_crate {
        return false;
    }
    let name = path.rsplit("::").next().unwrap_or("");
    matches!(
        name,
        "OnceLock"
            | "OnceCell"
            | "LazyLock"
            | "LazyCell"
            | "Lazy"
            | "RefCell"
            | "Cell"
            | "UnsafeCell"
            | "Mutex"
            | "RwLock"
            | "Vec"
            | "VecDeque"
            | "HashMap"
            | "BTreeMap"
    )
}

/// Pure-string matcher for `core::mem::replace`, `core::ptr::replace`,
/// inherent `(*mut T)::replace`, and `NonNull::replace`.
#[inline]
pub(crate) fn is_mem_or_ptr_replace_path(def_path: &str, method: &str) -> bool {
    matches!(def_path, "core::mem::replace" | "std::mem::replace")
        || ((def_path.starts_with("core::ptr::") || def_path.starts_with("std::ptr::"))
            && method == "replace")
}

/// Pure-string matcher for `core::mem::swap`, `core::ptr::swap`,
/// `core::ptr::swap_nonoverlapping`, and inherent `(*mut T)::swap` /
/// `NonNull::swap`.
#[inline]
pub(crate) fn is_mem_or_ptr_swap_path(def_path: &str, method: &str) -> bool {
    matches!(def_path, "core::mem::swap" | "std::mem::swap")
        || ((def_path.starts_with("core::ptr::") || def_path.starts_with("std::ptr::"))
            && matches!(method, "swap" | "swap_nonoverlapping"))
}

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
    /// Extra pointer/box dereference layers between `Future::poll`'s `Pin<&mut Self>`
    /// argument and the concrete coroutine state heap (0 for `Pin<&mut Coro>` or
    /// `Pin<&mut dyn Future>`, 1 for `Pin<&mut Pin<Box<dyn Future>>>` /
    /// `Pin<&mut Box<dyn Future>>` / `Pin<&mut Pin<&mut dyn Future>>`).
    pub future_extra_derefs: u8,
    /// Basic block of the call terminator in the caller; combined with the
    /// caller's `func` id it forms the `CallSite` for context extension.
    pub bb: u32,
    pub dest: LocId,
    /// When the call's MIR destination is a projected place (e.g. `(*p).f = call()`
    /// or a coroutine's `((*_1.0) as variant#N).k = call()`), holds the lvalue
    /// address of that projected destination so aggregate return fields written
    /// onto `dest.prefix` are also stored into `(*dest_proj_addr).prefix`.
    pub dest_proj_addr: Option<LocId>,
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

/// Store every non-empty field-path prefix of composite value `src_val` into
/// `*dst_ptr` via `Offset { dst: tmp, src: dst_ptr, suffix: prefix }` +
/// `Store { dst: tmp, src: src_val.prefix }`. Rustc-free so it is unit-tested
/// directly against `Solver`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_aggregate_store_to_ptr_paths(
    arena: &mut LocArena,
    out: &mut ConstraintSet,
    next_temp: &mut u32,
    func: u32,
    ctx_id: ContextId,
    dst_ptr: LocId,
    src_val: LocId,
    leaf_paths: &[FieldPath],
) {
    let empty = arena.empty_path();
    let mut seen: FxHashSet<FieldPath> = FxHashSet::default();
    for &p in leaf_paths {
        let elems: SmallVec<[ProjElem; 8]> = SmallVec::from_slice(arena.path(p));
        let mut prefix = empty;
        for e in elems {
            prefix = arena.extend_path(prefix, e);
            if !seen.insert(prefix) {
                continue;
            }
            if let Some(src_f) = arena.project(src_val, prefix) {
                let id = *next_temp;
                *next_temp += 1;
                let dst_f = arena.var_ctx_id(ctx_id, func, id, empty);
                out.add(Constraint::Offset {
                    dst: dst_f,
                    src: dst_ptr,
                    suffix: prefix,
                });
                out.add(Constraint::Store {
                    dst: dst_f,
                    src: src_f,
                });
            }
        }
    }
}

/// Load every non-empty field-path prefix of a composite value from `*src_ptr`
/// into `dst_val.prefix`, optionally forwarding each loaded field slot into
/// `(*dest_proj_addr).(dest_base_prefix ++ prefix)` when the call destination
/// is a projected MIR place. Rustc-free so it is unit-tested directly.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_aggregate_load_from_ptr_paths(
    arena: &mut LocArena,
    out: &mut ConstraintSet,
    next_temp: &mut u32,
    func: u32,
    ctx_id: ContextId,
    dst_val: LocId,
    src_ptr: LocId,
    leaf_paths: &[FieldPath],
    dest_proj_addr: Option<LocId>,
    dest_base_prefix: FieldPath,
) {
    let empty = arena.empty_path();
    let base_elems: SmallVec<[ProjElem; 4]> = SmallVec::from_slice(arena.path(dest_base_prefix));
    let mut seen: FxHashSet<FieldPath> = FxHashSet::default();
    for &p in leaf_paths {
        let elems: SmallVec<[ProjElem; 8]> = SmallVec::from_slice(arena.path(p));
        let mut prefix = empty;
        for e in elems {
            prefix = arena.extend_path(prefix, e);
            if !seen.insert(prefix) {
                continue;
            }
            if let Some(dst_f) = arena.project(dst_val, prefix) {
                let id = *next_temp;
                *next_temp += 1;
                let src_f = arena.var_ctx_id(ctx_id, func, id, empty);
                out.add(Constraint::Offset {
                    dst: src_f,
                    src: src_ptr,
                    suffix: prefix,
                });
                out.add(Constraint::Load {
                    dst: dst_f,
                    src: src_f,
                });
                if let Some(addr) = dest_proj_addr {
                    let mut full_prefix = empty;
                    for &be in &base_elems {
                        full_prefix = arena.extend_path(full_prefix, be);
                    }
                    let tail: SmallVec<[ProjElem; 8]> = SmallVec::from_slice(arena.path(prefix));
                    for te in tail {
                        full_prefix = arena.extend_path(full_prefix, te);
                    }
                    let fid = *next_temp;
                    *next_temp += 1;
                    let addr_f = arena.var_ctx_id(ctx_id, func, fid, empty);
                    out.add(Constraint::Offset {
                        dst: addr_f,
                        src: addr,
                        suffix: full_prefix,
                    });
                    out.add(Constraint::Store {
                        dst: addr_f,
                        src: dst_f,
                    });
                }
            }
        }
    }
}

/// Swap every non-empty field-path prefix of a composite value between `*ptr_a`
/// and `*ptr_b` using fresh per-prefix temporaries. Rustc-free so it is
/// unit-tested directly against `Solver`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_aggregate_swap_ptrs_paths(
    arena: &mut LocArena,
    out: &mut ConstraintSet,
    next_temp: &mut u32,
    func: u32,
    ctx_id: ContextId,
    ptr_a: LocId,
    ptr_b: LocId,
    leaf_paths: &[FieldPath],
) {
    let empty = arena.empty_path();
    let mut seen: FxHashSet<FieldPath> = FxHashSet::default();
    for &p in leaf_paths {
        let elems: SmallVec<[ProjElem; 8]> = SmallVec::from_slice(arena.path(p));
        let mut prefix = empty;
        for e in elems {
            prefix = arena.extend_path(prefix, e);
            if !seen.insert(prefix) {
                continue;
            }
            let base0 = *next_temp;
            *next_temp += 4;
            let a_f = arena.var_ctx_id(ctx_id, func, base0, empty);
            let b_f = arena.var_ctx_id(ctx_id, func, base0 + 1, empty);
            let lv_a = arena.var_ctx_id(ctx_id, func, base0 + 2, empty);
            let lv_b = arena.var_ctx_id(ctx_id, func, base0 + 3, empty);
            out.add(Constraint::Offset {
                dst: a_f,
                src: ptr_a,
                suffix: prefix,
            });
            out.add(Constraint::Offset {
                dst: b_f,
                src: ptr_b,
                suffix: prefix,
            });
            out.add(Constraint::Load { dst: lv_a, src: a_f });
            out.add(Constraint::Load { dst: lv_b, src: b_f });
            out.add(Constraint::Store { dst: a_f, src: lv_b });
            out.add(Constraint::Store { dst: b_f, src: lv_a });
        }
    }
}

/// rustc-free mirror of a MIR projection element used by the place walk.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProjKind {
    Field(u32),
    Deref,
    Index,
    ConstIndex(u32),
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
                ProjKind::ConstIndex(i) => ProjElem::ConstIndex(*i),
                ProjKind::Deref => unreachable!("deref is not a path elem"),
            };
            p = self.arena.extend_path(p, pe);
        }
        p
    }

    /// Node whose points-to set is the set of lvalue locations `place` denotes
    /// (i.e. what `&place` points to).
    pub fn place_addr(&mut self, local: u32, proj: &[ProjKind]) -> LocId {
        if is_pure_field_proj(proj) {
            let path = self.intern_suffix(proj);
            let slot = self.slot(local, path);
            let cur0 = self.fresh();
            self.cs.add(Constraint::AddressOf {
                dst: cur0,
                obj: slot,
            });
            return cur0;
        }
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
                ProjKind::Field(_) | ProjKind::Index | ProjKind::ConstIndex(_) => pending.push(*e),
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
        if is_pure_field_proj(proj) {
            let path = self.intern_suffix(proj);
            return self.slot(local, path);
        }
        let addr = self.place_addr(local, proj);
        let v = self.fresh();
        self.cs.add(Constraint::Load { dst: v, src: addr }); // value = *addr
        v
    }
}

#[inline]
fn is_pure_field_proj(proj: &[ProjKind]) -> bool {
    proj.len() <= super::loc::FIELD_DEPTH_CAP
        && proj.iter().all(|e| matches!(e, ProjKind::Field(_)))
}

/// Context-independent intra-procedural MIR analysis cached per `Instance` so
/// k-CFA (`k >= 1`) never recomputes constant array indices or SSA renaming
/// plans when translating the same body under multiple calling contexts.
pub struct CachedBodyAnalysis {
    const_usize_locals: FxHashMap<rustc_middle::mir::Local, u32>,
    ssa_plan: SsaPlan,
    next_temp_after_ssa: u32,
}

pub(crate) fn compute_body_analysis<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    caller: Instance<'tcx>,
) -> CachedBodyAnalysis {
    let typing_env = TypingEnv::post_analysis_no_rigid_aliases(tcx, caller.def_id());
    let mut next_temp = u32::try_from(body.local_decls.len())
        .unwrap_or(1_000_000)
        .max(1_000_000);
    let const_usize_locals = compute_const_usize_locals(tcx, body, typing_env);
    let ssa_plan = build_mir_ssa_plan(tcx, body, caller, typing_env, &mut next_temp);
    CachedBodyAnalysis {
        const_usize_locals,
        ssa_plan,
        next_temp_after_ssa: next_temp,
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
    body_analysis: &'a CachedBodyAnalysis,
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
    unsize_sites: &mut Vec<(LocId, ty::Ty<'tcx>, ty::Ty<'tcx>, FieldPath)>,
    ssa_term_ver: &mut FxHashMap<(u32, u32, u32), u32>,
    seeded_globals: &mut FxHashSet<(u64, ty::Ty<'tcx>)>,
) -> Vec<PendingCall<'tcx>> {
    let typing_env = TypingEnv::post_analysis_no_rigid_aliases(tcx, caller.def_id());
    let next_temp = body_analysis.next_temp_after_ssa;
    let ssa_plan = &body_analysis.ssa_plan;

    // Emit SSA phi-merge edges and pure-sink back-edges into each original MIR
    // local slot (ensuring external queries on original locals remain sound
    // without ever feeding back into intra-procedural SSA versions).
    if !ssa_plan.eligible.is_empty() {
        let empty = arena.empty_path();
        for &(phi_dst, src_ver) in &ssa_plan.phi_copies {
            let dst = arena.var_ctx_id(ctx_id, func, phi_dst, empty);
            let src = arena.var_ctx_id(ctx_id, func, src_ver, empty);
            constraints.add(Constraint::Copy { dst, src });
        }
        for &(orig_local, def_ver) in &ssa_plan.orig_sink_copies {
            let dst = arena.var_ctx_id(ctx_id, func, orig_local, empty);
            let src = arena.var_ctx_id(ctx_id, func, def_ver, empty);
            constraints.add(Constraint::Copy { dst, src });
        }
    }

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
        seeded_globals,
        const_usize_locals: &body_analysis.const_usize_locals,
        cur_ssa: FxHashMap::default(),
        pending: Vec::new(),
        call_counter: 0,
        next_temp,
    };
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        let bb_u32 = bb.as_u32();
        builder.cur_ssa.clear();
        if !ssa_plan.eligible.is_empty() {
            for &local in &ssa_plan.eligible {
                if let Some(ver) = ssa_plan.bb_entry_ver.get(&(local, bb_u32)).copied() {
                    builder.cur_ssa.insert(local, ver);
                }
            }
        }
        for (stmt_idx, stmt) in data.statements.iter().enumerate() {
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (place, rvalue) = &**assign;
                let ssa_def = if place.projection.is_empty() {
                    ssa_plan
                        .stmt_def_ver
                        .get(&(place.local.as_u32(), bb_u32, stmt_idx))
                        .copied()
                } else {
                    None
                };
                builder.process_assignment(place, rvalue, ssa_def);
                if let Some(new_ver) = ssa_def {
                    builder.cur_ssa.insert(place.local.as_u32(), new_ver);
                }
            }
        }
        if !ssa_plan.eligible.is_empty() {
            for &local in &ssa_plan.eligible {
                if let Some(&ver) = builder.cur_ssa.get(&local)
                    && ver != local
                {
                    ssa_term_ver.insert((func, local, bb_u32), ver);
                }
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
            let ssa_def = if destination.projection.is_empty() {
                ssa_plan
                    .term_def_ver
                    .get(&(destination.local.as_u32(), bb_u32))
                    .copied()
            } else {
                None
            };
            builder.process_call(bb_u32, callee, args, destination, ssa_def, registry);
        } else if let TerminatorKind::Drop { place, .. } = &term.kind {
            builder.process_drop(bb_u32, place);
        }
    }
    builder.pending
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SsaTermKind {
    NonCall,
    /// `Call` terminator whose normal return edge (if non-diverging) targets `normal`.
    /// Any other outgoing successor (cleanup/unwind edge) carries the pre-call version.
    Call { normal: Option<usize> },
}

/// Rustc-free input to intra-procedural SSA version planning over a CFG.
struct SsaCfgInput {
    num_bbs: usize,
    succs: Vec<Vec<usize>>,
    /// Per basic block terminator kind (distinguishing normal post-call exits
    /// from cleanup/unwind pre-call exits, including diverging calls where `normal == None`).
    term_kind: Vec<SsaTermKind>,
    eligible_locals: Vec<u32>,
    /// Per basic block, ordered statement indices that define an eligible local: `(stmt_idx, local)`.
    stmt_defs: Vec<Vec<(usize, u32)>>,
    /// Per basic block, optional `Call` destination eligible local.
    term_defs: Vec<Option<u32>>,
}

/// Solved intra-procedural SSA version renaming plan for non-address-taken
/// multi-def pointer/reference locals.
#[derive(Default)]
struct SsaPlan {
    eligible: Vec<u32>,
    /// `(orig_local, bb)` -> active SSA version at basic-block entry.
    bb_entry_ver: FxHashMap<(u32, u32), u32>,
    /// `(orig_local, bb, stmt_idx)` -> fresh SSA version defined by that `Assign`.
    stmt_def_ver: FxHashMap<(u32, u32, usize), u32>,
    /// `(orig_local, bb)` -> fresh SSA version defined by that `Call` destination.
    term_def_ver: FxHashMap<(u32, u32), u32>,
    /// `(phi_dst_ver, src_ver)` edges to emit as `Copy` constraints.
    phi_copies: Vec<(u32, u32)>,
    /// `(orig_local, def_ver)` pure-sink edges so direct queries on `orig_local`
    /// still observe the full flow-insensitive union.
    orig_sink_copies: Vec<(u32, u32)>,
}

/// Compute a sound intra-procedural SSA version plan over an arbitrary CFG
/// (including branches, loops, irreducible loops, and call-unwind edges).
fn compute_ssa_cfg_plan(input: &SsaCfgInput, next_temp: &mut u32) -> SsaPlan {
    let mut plan = SsaPlan::default();
    if input.num_bbs == 0 || input.eligible_locals.is_empty() {
        return plan;
    }
    plan.eligible = input.eligible_locals.clone();

    // 1. Reachable blocks + Reverse Post-Order (RPO) from bb0.
    let n = input.num_bbs;
    let mut visited = vec![false; n];
    let mut postorder: Vec<usize> = Vec::with_capacity(n);
    let mut stack: Vec<(usize, usize)> = vec![(0, 0)];
    visited[0] = true;
    while let Some((u, pos)) = stack.last_mut() {
        let u_idx = *u;
        if *pos < input.succs[u_idx].len() {
            let v = input.succs[u_idx][*pos];
            *pos += 1;
            if v < n && !visited[v] {
                visited[v] = true;
                stack.push((v, 0));
            }
        } else {
            postorder.push(u_idx);
            stack.pop();
        }
    }
    postorder.reverse();
    let rpo = postorder;
    let mut rpo_idx = vec![usize::MAX; n];
    for (order, &bb) in rpo.iter().enumerate() {
        rpo_idx[bb] = order;
    }

    // Reachable deduplicated predecessor lists.
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    for &u in &rpo {
        for &v in &input.succs[u] {
            if v < n && visited[v] && !preds[v].contains(&u) {
                preds[v].push(u);
            }
        }
    }

    let mut alloc_ver = || {
        let v = *next_temp;
        *next_temp += 1;
        v
    };

    // 2. Per eligible local: insert phi merge versions at multi-pred / back-edge
    //    blocks, simulate RPO defs, and wire phi predecessor copies.
    for &local in &input.eligible_locals {
        let mut entry_phi: Vec<Option<u32>> = vec![None; n];
        for &bb in &rpo {
            let needs_phi = preds[bb].len() >= 2
                || preds[bb].iter().any(|&p| rpo_idx[p] >= rpo_idx[bb]);
            if needs_phi {
                entry_phi[bb] = Some(alloc_ver());
            }
        }

        let mut exit_normal: Vec<Option<u32>> = vec![None; n];
        let mut exit_unwind: Vec<Option<u32>> = vec![None; n];

        let edge_ver = |p: usize,
                        succ: usize,
                        en: &[Option<u32>],
                        eu: &[Option<u32>]|
         -> Option<u32> {
            match input.term_kind[p] {
                SsaTermKind::Call { normal } => {
                    if normal == Some(succ) {
                        en[p]
                    } else {
                        eu[p]
                    }
                }
                SsaTermKind::NonCall => en[p],
            }
        };

        for &bb in &rpo {
            let mut cur = if let Some(phi) = entry_phi[bb] {
                Some(phi)
            } else if preds[bb].len() == 1 {
                edge_ver(preds[bb][0], bb, &exit_normal, &exit_unwind)
            } else {
                None
            };
            if let Some(v) = cur {
                plan.bb_entry_ver.insert((local, bb as u32), v);
            }
            for &(stmt_idx, def_local) in &input.stmt_defs[bb] {
                if def_local == local {
                    let v = alloc_ver();
                    plan.stmt_def_ver.insert((local, bb as u32, stmt_idx), v);
                    plan.orig_sink_copies.push((local, v));
                    cur = Some(v);
                }
            }
            let pre_term = cur;
            if input.term_defs[bb] == Some(local) {
                let v = alloc_ver();
                plan.term_def_ver.insert((local, bb as u32), v);
                plan.orig_sink_copies.push((local, v));
                exit_normal[bb] = Some(v);
                exit_unwind[bb] = pre_term;
            } else {
                exit_normal[bb] = pre_term;
                exit_unwind[bb] = pre_term;
            }
        }

        for &bb in &rpo {
            let Some(phi) = entry_phi[bb] else {
                continue;
            };
            for &p in &preds[bb] {
                if let Some(src_v) = edge_ver(p, bb, &exit_normal, &exit_unwind)
                    && src_v != phi
                {
                    plan.phi_copies.push((phi, src_v));
                }
            }
        }
    }

    plan
}

/// Discover non-param, non-address-taken single-definition `usize` constant
/// locals (`< CONST_INDEX_CAP`) so fixed-size array MIR indexing (`arr[_idx]`
/// where `_idx = const 0usize`) resolves to `ProjKind::ConstIndex(k)`.
pub(crate) fn compute_const_usize_locals<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    typing_env: TypingEnv<'tcx>,
) -> FxHashMap<rustc_middle::mir::Local, u32> {
    let arg_count = body.arg_count;
    let mut def_count: FxHashMap<rustc_middle::mir::Local, u32> = FxHashMap::default();
    let mut const_val: FxHashMap<rustc_middle::mir::Local, u32> = FxHashMap::default();
    let mut disqualified: FxHashSet<rustc_middle::mir::Local> = FxHashSet::default();

    for bb_data in body.basic_blocks.iter() {
        for stmt in &bb_data.statements {
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (place, rvalue) = &**assign;
                if place.local.as_usize() > arg_count {
                    *def_count.entry(place.local).or_insert(0) += 1;
                    if !place.projection.is_empty() {
                        disqualified.insert(place.local);
                    } else if let Rvalue::Use(Operand::Constant(c), _) = rvalue
                        && matches!(c.ty().kind(), ty::TyKind::Uint(ty::UintTy::Usize))
                        && !c.const_.has_non_region_param()
                        && let Some(val) = c.const_.try_eval_target_usize(tcx, typing_env)
                        && val < CONST_INDEX_CAP as u64
                    {
                        const_val.insert(place.local, val as u32);
                    }
                }
                if let Rvalue::Ref(_, _, src)
                | Rvalue::RawPtr(_, src)
                | Rvalue::Reborrow(_, _, src) = rvalue
                {
                    disqualified.insert(src.local);
                }
            }
        }
        match &bb_data.terminator.kind {
            TerminatorKind::Call { destination, .. } => {
                *def_count.entry(destination.local).or_insert(0) += 1;
                disqualified.insert(destination.local);
            }
            TerminatorKind::Yield { resume_arg, .. } => {
                *def_count.entry(resume_arg.local).or_insert(0) += 1;
                disqualified.insert(resume_arg.local);
            }
            TerminatorKind::InlineAsm { operands, .. } => {
                for op in operands {
                    match op {
                        rustc_middle::mir::InlineAsmOperand::Out { place: Some(p), .. }
                        | rustc_middle::mir::InlineAsmOperand::InOut {
                            out_place: Some(p),
                            ..
                        } => {
                            disqualified.insert(p.local);
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    const_val
        .into_iter()
        .filter(|(local, _)| !disqualified.contains(local) && def_count.get(local) == Some(&1))
        .collect()
}

/// Discover the exact set of non-param, non-address-taken `Ref`/`RawPtr`
/// locals with `>= 2` whole-local definitions that PTA's intra-procedural SSA
/// splits across basic blocks. Shared with the MIR frontend so `site_bb` is
/// attached exclusively to locals that PTA actually SSA-splits.
pub(crate) fn compute_ssa_eligible_locals<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    caller: Instance<'tcx>,
    typing_env: TypingEnv<'tcx>,
) -> FxHashSet<rustc_middle::mir::Local> {
    let mut dummy_temp = u32::try_from(body.local_decls.len())
        .unwrap_or(1_000_000)
        .max(1_000_000);
    let plan = build_mir_ssa_plan(tcx, body, caller, typing_env, &mut dummy_temp);
    plan.eligible
        .into_iter()
        .map(rustc_middle::mir::Local::from_u32)
        .collect()
}

/// Build an intra-procedural [`SsaPlan`] for non-param, non-address-taken
/// `Ref`/`RawPtr` locals that have `>= 2` whole-local definitions in `body`.
fn build_mir_ssa_plan<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    caller: Instance<'tcx>,
    typing_env: TypingEnv<'tcx>,
    next_temp: &mut u32,
) -> SsaPlan {
    let arg_count = body.arg_count;
    let mut candidates: FxHashSet<u32> = FxHashSet::default();
    for (local, decl) in body.local_decls.iter_enumerated() {
        if local.as_usize() <= arg_count {
            continue;
        }
        let ty = crate::util::safe_instantiate_mir_ty(tcx, caller, typing_env, decl.ty);
        if matches!(ty.kind(), ty::TyKind::Ref(..) | ty::TyKind::RawPtr(..)) {
            candidates.insert(local.as_u32());
        }
    }
    if candidates.is_empty() {
        return SsaPlan::default();
    }

    let n = body.basic_blocks.len();
    let mut def_count: FxHashMap<u32, u32> = FxHashMap::default();
    let mut addr_taken: FxHashSet<u32> = FxHashSet::default();
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut term_kind: Vec<SsaTermKind> = vec![SsaTermKind::NonCall; n];
    let mut stmt_defs: Vec<Vec<(usize, u32)>> = vec![Vec::new(); n];
    let mut term_defs: Vec<Option<u32>> = vec![None; n];

    for (bb, bb_data) in body.basic_blocks.iter_enumerated() {
        let u = bb.index();
        for tgt in bb_data.terminator.successors() {
            if tgt.index() < n {
                succs[u].push(tgt.index());
            }
        }
        for (stmt_idx, stmt) in bb_data.statements.iter().enumerate() {
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (place, rvalue) = &**assign;
                let lhs_id = place.local.as_u32();
                if candidates.contains(&lhs_id) {
                    if place.projection.is_empty() {
                        *def_count.entry(lhs_id).or_insert(0) += 1;
                        stmt_defs[u].push((stmt_idx, lhs_id));
                    } else if place.projection.first() != Some(&ProjectionElem::Deref) {
                        addr_taken.insert(lhs_id);
                    }
                }
                // Distinguish `&r` (address-taken stack slot -> exclude) from
                // `&(*r)` / `&(*r).f` reborrow (first projection is `Deref` -> read-only).
                if let Rvalue::Ref(_, _, src)
                | Rvalue::RawPtr(_, src)
                | Rvalue::Reborrow(_, _, src) = rvalue
                {
                    let src_id = src.local.as_u32();
                    if candidates.contains(&src_id)
                        && src.projection.first() != Some(&ProjectionElem::Deref)
                    {
                        addr_taken.insert(src_id);
                    }
                }
            }
        }
        match &bb_data.terminator.kind {
            TerminatorKind::Call {
                destination,
                target,
                ..
            } => {
                term_kind[u] = SsaTermKind::Call {
                    normal: target.map(|t| t.index()),
                };
                let dst_id = destination.local.as_u32();
                if candidates.contains(&dst_id) {
                    if destination.projection.is_empty() {
                        *def_count.entry(dst_id).or_insert(0) += 1;
                        term_defs[u] = Some(dst_id);
                    } else if destination.projection.first() != Some(&ProjectionElem::Deref) {
                        addr_taken.insert(dst_id);
                    }
                }
            }
            TerminatorKind::Yield { resume_arg, .. } => {
                addr_taken.insert(resume_arg.local.as_u32());
            }
            TerminatorKind::Drop { place, .. } => {
                let pid = place.local.as_u32();
                if candidates.contains(&pid) && place.projection.is_empty() {
                    addr_taken.insert(pid);
                }
            }
            TerminatorKind::InlineAsm { operands, .. } => {
                for op in operands {
                    match op {
                        rustc_middle::mir::InlineAsmOperand::Out { place: Some(p), .. }
                        | rustc_middle::mir::InlineAsmOperand::InOut {
                            out_place: Some(p),
                            ..
                        } => {
                            addr_taken.insert(p.local.as_u32());
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    let mut eligible_locals: Vec<u32> = def_count
        .into_iter()
        .filter_map(|(l, cnt)| (cnt >= 2 && !addr_taken.contains(&l)).then_some(l))
        .collect();
    if eligible_locals.is_empty() {
        return SsaPlan::default();
    }
    eligible_locals.sort_unstable();

    let input = SsaCfgInput {
        num_bbs: n,
        succs,
        term_kind,
        eligible_locals,
        stmt_defs,
        term_defs,
    };
    compute_ssa_cfg_plan(&input, next_temp)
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
    unsize_sites: &'a mut Vec<(LocId, ty::Ty<'tcx>, ty::Ty<'tcx>, FieldPath)>,
    /// Already-seeded `(global_key, erased_pointee_ty)` pairs for 2-hop static
    /// container seeding, preventing redundant type walks across call sites.
    seeded_globals: &'a mut FxHashSet<(u64, ty::Ty<'tcx>)>,
    /// Single-def constant `usize` locals (`< CONST_INDEX_CAP`) for fixed-array indexing.
    const_usize_locals: &'a FxHashMap<rustc_middle::mir::Local, u32>,
    /// Active SSA version per eligible `Ref`/`RawPtr` local at the current program point.
    cur_ssa: FxHashMap<u32, u32>,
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
    fn extend_path_with(&mut self, base: FieldPath, suffix: FieldPath) -> FieldPath {
        let elems: Vec<ProjElem> = self.arena.path(suffix).to_vec();
        let mut p = base;
        for e in elems {
            p = self.arena.extend_path(p, e);
        }
        p
    }

    /// Resolve the active SSA version for reading `local` at the current program point.
    #[inline]
    fn read_local(&self, local: u32) -> u32 {
        self.cur_ssa.get(&local).copied().unwrap_or(local)
    }

    /// Convert a rustc MIR projection into the rustc-free [`ProjKind`] slice the
    /// place walk consumes. Fixed-size arrays qualifying under the shared
    /// `const_indexable_array_len` predicate use `ConstIndex(k)` for constant
    /// offsets; slices, larger/high-fanout arrays, and dynamic indices use
    /// `Index` (which soundly intersects `ConstIndex` children in the solver).
    /// `Subslice` preserves slice dimensionality and is a projection no-op.
    fn place_proj_kinds(&mut self, place: &Place<'tcx>) -> SmallVec<[ProjKind; 4]> {
        let mut out: SmallVec<[ProjKind; 4]> = SmallVec::new();
        for (base, elem) in place.iter_projections() {
            match elem {
                ProjectionElem::Field(f, _) => {
                    let base_place_ty = base.ty(self.body, self.tcx);
                    let base_ty = crate::util::safe_instantiate_mir_ty(
                        self.tcx,
                        self.caller,
                        self.typing_env,
                        base_place_ty.ty,
                    );
                    if let Some(v_idx) = base_place_ty.variant_index
                        && let ty::TyKind::Coroutine(cid, coro_args) = *base_ty.kind()
                    {
                        if let Some(encoded) =
                            resolve_coroutine_saved_field(self.tcx, cid, coro_args, v_idx, f)
                        {
                            out.push(ProjKind::Field(encoded));
                        } else {
                            out.push(ProjKind::Index);
                            out.push(ProjKind::Field(f.as_u32()));
                        }
                        continue;
                    }
                    // Union fields share overlapping storage at the union's base slot
                    // (including `core::mem::MaybeUninit<T>`), `ManuallyDrop<T>` /
                    // `PinMacroHelper<T>` are transparent wrappers, and `Box<T>.0`
                    // (`BoxRaw<T>`, emitted by rustc's `BoxDerefTransmute` MIR lowering)
                    // carries the exact same heap pointer as `Box<T>` itself.
                    let skip_field = if let Some(d) = base_ty.ty_adt_def() {
                        if d.is_union() {
                            true
                        } else {
                            let p = self.cached_def_path(d.did());
                            is_transparent_wrapper_adt_path(p.as_ref())
                                || (f.as_u32() == 0
                                    && (p.as_ref() == "alloc::boxed::Box"
                                        || p.as_ref() == "std::boxed::Box"))
                        }
                    } else {
                        false
                    };
                    if !skip_field {
                        out.push(ProjKind::Field(f.as_u32()));
                    }
                }
                ProjectionElem::Deref => out.push(ProjKind::Deref),
                ProjectionElem::Index(idx_local) => {
                    let base_ty = crate::util::safe_instantiate_mir_ty(
                        self.tcx,
                        self.caller,
                        self.typing_env,
                        base.ty(self.body, self.tcx).ty,
                    );
                    // Use the shared `const_indexable_array_len` predicate so
                    // reads, writes, and `typeutil::flatten` always agree 100%.
                    if let Some(arr_len) = const_indexable_array_len(
                        self.tcx,
                        self.typing_env,
                        base_ty,
                        self.expansion_policy,
                    ) && let Some(&cidx) = self.const_usize_locals.get(&idx_local)
                        && cidx < arr_len
                    {
                        out.push(ProjKind::ConstIndex(cidx));
                    } else {
                        out.push(ProjKind::Index);
                    }
                }
                ProjectionElem::ConstantIndex {
                    offset,
                    from_end: false,
                    ..
                } => {
                    let base_ty = crate::util::safe_instantiate_mir_ty(
                        self.tcx,
                        self.caller,
                        self.typing_env,
                        base.ty(self.body, self.tcx).ty,
                    );
                    if let Some(arr_len) = const_indexable_array_len(
                        self.tcx,
                        self.typing_env,
                        base_ty,
                        self.expansion_policy,
                    ) && offset < arr_len as u64
                    {
                        out.push(ProjKind::ConstIndex(offset as u32));
                    } else {
                        out.push(ProjKind::Index);
                    }
                }
                ProjectionElem::ConstantIndex { from_end: true, .. } => {
                    out.push(ProjKind::Index);
                }
                // `Subslice` (`&arr[1..]` / `ref rest @ ..`) preserves slice
                // dimensionality (`[T]` -> `[T]`), so pushing `Index` here would
                // double-index subsequent `rest[i]` accesses (`[*][*]`). Treat as
                // no-op; subsequent indexing on `TyKind::Slice` emits a single `Index`.
                // `Downcast` on `TyKind::Coroutine` is resolved canonically at the
                // immediately following `Field` via `CoroutineLayout::variant_fields`.
                ProjectionElem::Subslice { .. } | ProjectionElem::Downcast(_, _) => {}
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

    /// Value node for a Move/Copy operand, static/promoted reference, function
    /// item, or by-value `const` 2-hop container (`const { Cell::new(...) }`).
    fn operand_value(&mut self, op: &Operand<'tcx>) -> Option<LocId> {
        match op {
            Operand::Move(p) | Operand::Copy(p) => {
                let proj = self.place_proj_kinds(p);
                let local = self.read_local(p.local.as_u32());
                let mut w = self.walk();
                Some(w.place_value(local, &proj))
            }
            Operand::Constant(c) => self
                .static_ref_global(c.const_)
                .or_else(|| self.fn_item_global(c.ty()))
                .or_else(|| self.const_container_operand(c.ty())),
            _ => None,
        }
    }

    /// Seed a fresh 2-hop heap object when a by-value constant operand directly
    /// has a 2-hop container type (e.g. `const C: Cell<T> = Cell::new(..)` or
    /// `const { OnceLock::new() }`), matching runtime `::new()` indirection.
    fn const_container_operand(&mut self, raw_ty: ty::Ty<'tcx>) -> Option<LocId> {
        let ty = crate::util::safe_instantiate_mir_ty(
            self.tcx,
            self.caller,
            self.typing_env,
            raw_ty,
        );
        let ty::TyKind::Adt(adt, _) = *ty.kind() else {
            return None;
        };
        let path = self.cached_def_path(adt.did());
        if !is_two_hop_container_adt_path(path.as_ref()) {
            return None;
        }
        self.call_counter += 1;
        let empty = self.arena.empty_path();
        let heap = self.arena.heap_ctx_id(
            self.ctx_id,
            AllocSite {
                func: self.func,
                bb: 0,
                idx: self.call_counter,
            },
            empty,
        );
        let tmp = self.walk().fresh();
        self.constraints.add(Constraint::AddressOf {
            dst: tmp,
            obj: heap,
        });
        Some(tmp)
    }

    /// Value node for a call argument operand. When the argument is a projected
    /// aggregate place (`foo(outer.holder)` or `Arc::new(outer.holder)`),
    /// `place_value` loads only the base slot into a fresh temporary; materialize
    /// its aggregate subfields on that temporary so callee / box-ctor binding
    /// preserves every field soundly.
    fn operand_arg_value(&mut self, op: &Operand<'tcx>) -> Option<LocId> {
        let val = self.operand_value(op)?;
        if let Some(p) = op.place()
            && let super::loc::AbstractLoc::Var {
                base: temp_base,
                path,
                ..
            } = *self.arena.loc(val)
            && temp_base >= 1_000_000
            && self.arena.path(path).is_empty()
        {
            let ty = p.ty(self.body, self.tcx).ty;
            self.expand_aggregate_copy_ty(ty, &[], temp_base, op);
        }
        Some(val)
    }

    /// Forward `dest.prefix` into `(*dest_proj_addr).prefix` when a call's MIR
    /// destination is a projected place (e.g. coroutine saved locals or `(*p).f`).
    fn forward_dest_prefix_to_proj_addr(
        &mut self,
        dest_proj_addr: Option<LocId>,
        dest: LocId,
        prefix: FieldPath,
    ) {
        if let Some(addr) = dest_proj_addr
            && let Some(dest_f) = self.arena.project(dest, prefix)
        {
            let addr_f = self.walk().fresh();
            self.constraints.add(Constraint::Offset {
                dst: addr_f,
                src: addr,
                suffix: prefix,
            });
            self.constraints.add(Constraint::Store {
                dst: addr_f,
                src: dest_f,
            });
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
        let inst_ty = crate::util::safe_instantiate_mir_ty(
            self.tcx,
            self.caller,
            self.typing_env,
            const_.ty(),
        );
        let pointee_ty = match *inst_ty.kind() {
            ty::TyKind::Ref(_, inner, _) | ty::TyKind::RawPtr(inner, _) => inner,
            _ => inst_ty,
        };
        self.seed_static_container_slots(key, pointee_ty);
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

    /// Seed every 2-hop sync/cell/collection container reachable at or inside
    /// `Global(key)` (including fields of static structs, tuples, arrays, and
    /// nested containers such as `static S: Mutex<RefCell<T>>`) with a
    /// deterministic synthetic inner global `Global(inner_key, path)`.
    ///
    /// This preserves the exact same 2-hop invariant as runtime `::new()`
    /// constructors (`pts(&GLOBAL) = { Global(key) }`, `pts(Global(key)) =
    /// { Global(inner_key) }`) so `OnceLock`, `OnceCell`, `RefCell`, `Cell`,
    /// `UnsafeCell`, `Mutex`, `RwLock`, and `LazyLock` models work identically
    /// for `static`/`const` items without self-corruption.
    fn seed_static_container_slots(&mut self, key: u64, raw_ty: ty::Ty<'tcx>) {
        if raw_ty.has_non_region_param() || is_pure_scalar_ty(raw_ty) {
            return;
        }
        let erased = self.tcx.erase_and_anonymize_regions(raw_ty);
        if !self.seeded_globals.insert((key, erased)) {
            return;
        }
        let empty = self.arena.empty_path();
        self.seed_static_container_slots_inner(key, erased, empty, 0, 0);
    }

    fn seed_static_container_slots_inner(
        &mut self,
        key: u64,
        ty: ty::Ty<'tcx>,
        path: FieldPath,
        walk_depth: usize,
        nest_depth: u8,
    ) {
        if walk_depth >= MAX_STATIC_CONTAINER_WALK_DEPTH
            || is_pure_scalar_ty(ty)
            || ty.has_non_region_param()
        {
            return;
        }
        match *ty.kind() {
            ty::TyKind::Adt(def, args) => {
                let def_path = self.cached_def_path(def.did());
                if is_two_hop_container_adt_path(def_path.as_ref()) {
                    if nest_depth >= MAX_STATIC_CONTAINER_NESTING {
                        return;
                    }
                    let next_depth = nest_depth + 1;
                    let inner_key = (key & !GLOBAL_INNER_DEPTH_MASK)
                        | ((next_depth as u64) << GLOBAL_INNER_DEPTH_SHIFT);
                    let container_slot = self.arena.global(key, path);
                    let inner_obj = self.arena.global(inner_key, path);
                    self.constraints.add(Constraint::AddressOf {
                        dst: container_slot,
                        obj: inner_obj,
                    });
                    if let Some(inner_ty) = args.types().next() {
                        let inner_norm = crate::util::safe_normalize_ty(
                            self.tcx,
                            self.typing_env,
                            ty::Unnormalized::new_wip(inner_ty),
                        );
                        self.seed_static_container_slots_inner(
                            inner_key,
                            inner_norm,
                            path,
                            walk_depth + 1,
                            next_depth,
                        );
                    }
                    return;
                }
                let is_local_key = def_path.as_ref() == "std::thread::local::LocalKey"
                    || def_path.as_ref() == "std::thread::LocalKey";
                if is_local_key {
                    if let Some(inner_ty) = args.types().next() {
                        let inner_norm = crate::util::safe_normalize_ty(
                            self.tcx,
                            self.typing_env,
                            ty::Unnormalized::new_wip(inner_ty),
                        );
                        self.seed_static_container_slots_inner(
                            key,
                            inner_norm,
                            path,
                            walk_depth + 1,
                            nest_depth,
                        );
                    }
                    return;
                }
                if def.is_union() || is_transparent_wrapper_adt_path(def_path.as_ref()) {
                    for f in &def.non_enum_variant().fields {
                        let fty = crate::util::safe_normalize_ty(
                            self.tcx,
                            self.typing_env,
                            f.ty(self.tcx, args),
                        );
                        self.seed_static_container_slots_inner(
                            key,
                            fty,
                            path,
                            walk_depth + 1,
                            nest_depth,
                        );
                    }
                    return;
                }
                if def.is_struct() {
                    for (i, f) in def.non_enum_variant().fields.iter().enumerate() {
                        let fty = crate::util::safe_normalize_ty(
                            self.tcx,
                            self.typing_env,
                            f.ty(self.tcx, args),
                        );
                        let fp = self.arena.extend_path(path, ProjElem::Field(i as u32));
                        self.seed_static_container_slots_inner(
                            key,
                            fty,
                            fp,
                            walk_depth + 1,
                            nest_depth,
                        );
                    }
                } else if def.is_enum() {
                    for variant in def.variants() {
                        for (i, f) in variant.fields.iter().enumerate() {
                            let fty = crate::util::safe_normalize_ty(
                                self.tcx,
                                self.typing_env,
                                f.ty(self.tcx, args),
                            );
                            let fp = self.arena.extend_path(path, ProjElem::Field(i as u32));
                            self.seed_static_container_slots_inner(
                                key,
                                fty,
                                fp,
                                walk_depth + 1,
                                nest_depth,
                            );
                        }
                    }
                }
            }
            ty::TyKind::Tuple(elems) => {
                for (i, elem) in elems.iter().enumerate() {
                    let fp = self.arena.extend_path(path, ProjElem::Field(i as u32));
                    self.seed_static_container_slots_inner(
                        key,
                        elem,
                        fp,
                        walk_depth + 1,
                        nest_depth,
                    );
                }
            }
            ty::TyKind::Array(elem, _) => {
                if let Some(n) =
                    const_indexable_array_len(self.tcx, self.typing_env, ty, self.expansion_policy)
                {
                    for i in 0..n {
                        let cp = self.arena.extend_path(path, ProjElem::ConstIndex(i));
                        self.seed_static_container_slots_inner(
                            key,
                            elem,
                            cp,
                            walk_depth + 1,
                            nest_depth,
                        );
                    }
                }
                let ip = self.arena.extend_path(path, ProjElem::Index);
                self.seed_static_container_slots_inner(
                    key,
                    elem,
                    ip,
                    walk_depth + 1,
                    nest_depth,
                );
            }
            ty::TyKind::Slice(elem) => {
                let ip = self.arena.extend_path(path, ProjElem::Index);
                self.seed_static_container_slots_inner(
                    key,
                    elem,
                    ip,
                    walk_depth + 1,
                    nest_depth,
                );
            }
            _ => {}
        }
    }

    /// Seed fresh `AllocSite` heaps for any 2-hop container nested inside a
    /// by-value `const` aggregate assigned to `lhs_local.(lhs_proj)` (e.g.
    /// `const S_EMPTY: MyState = MyState { cell: Cell::new(null_mut()) }; let s = S_EMPTY;`).
    fn seed_const_value_containers(
        &mut self,
        lhs_local: u32,
        lhs_proj: &[ProjKind],
        raw_ty: ty::Ty<'tcx>,
    ) {
        let ty = crate::util::safe_instantiate_mir_ty(
            self.tcx,
            self.caller,
            self.typing_env,
            raw_ty,
        );
        if is_pure_scalar_ty(ty) || ty.has_non_region_param() {
            return;
        }
        // Top-level 2-hop containers (`const C: Cell<T> = ...`) are already seeded
        // by `const_container_operand` via `operand_value`.
        if let ty::TyKind::Adt(def, _) = *ty.kind() {
            let def_path = self.cached_def_path(def.did());
            if is_two_hop_container_adt_path(def_path.as_ref()) {
                return;
            }
        }
        let mut proj = SmallVec::from_slice(lhs_proj);
        self.seed_const_value_containers_inner(lhs_local, &mut proj, ty, 0);
    }

    fn seed_const_value_containers_inner(
        &mut self,
        lhs_local: u32,
        proj: &mut SmallVec<[ProjKind; 8]>,
        ty: ty::Ty<'tcx>,
        walk_depth: usize,
    ) {
        if walk_depth >= MAX_STATIC_CONTAINER_WALK_DEPTH
            || is_pure_scalar_ty(ty)
            || ty.has_non_region_param()
        {
            return;
        }
        match *ty.kind() {
            ty::TyKind::Adt(def, args) => {
                let def_path = self.cached_def_path(def.did());
                if is_two_hop_container_adt_path(def_path.as_ref()) {
                    self.call_counter += 1;
                    let empty = self.arena.empty_path();
                    let heap = self.arena.heap_ctx_id(
                        self.ctx_id,
                        AllocSite {
                            func: self.func,
                            bb: 0,
                            idx: self.call_counter,
                        },
                        empty,
                    );
                    let tmp = self.walk().fresh();
                    self.constraints.add(Constraint::AddressOf {
                        dst: tmp,
                        obj: heap,
                    });
                    self.store_value(proj, lhs_local, tmp);
                    return;
                }
                if def.is_union() || is_transparent_wrapper_adt_path(def_path.as_ref()) {
                    for f in &def.non_enum_variant().fields {
                        let fty = crate::util::safe_normalize_ty(
                            self.tcx,
                            self.typing_env,
                            f.ty(self.tcx, args),
                        );
                        self.seed_const_value_containers_inner(
                            lhs_local,
                            proj,
                            fty,
                            walk_depth + 1,
                        );
                    }
                    return;
                }
                if def.is_struct() {
                    for (i, f) in def.non_enum_variant().fields.iter().enumerate() {
                        let fty = crate::util::safe_normalize_ty(
                            self.tcx,
                            self.typing_env,
                            f.ty(self.tcx, args),
                        );
                        proj.push(ProjKind::Field(i as u32));
                        self.seed_const_value_containers_inner(
                            lhs_local,
                            proj,
                            fty,
                            walk_depth + 1,
                        );
                        proj.pop();
                    }
                } else if def.is_enum() {
                    for variant in def.variants() {
                        for (i, f) in variant.fields.iter().enumerate() {
                            let fty = crate::util::safe_normalize_ty(
                                self.tcx,
                                self.typing_env,
                                f.ty(self.tcx, args),
                            );
                            proj.push(ProjKind::Field(i as u32));
                            self.seed_const_value_containers_inner(
                                lhs_local,
                                proj,
                                fty,
                                walk_depth + 1,
                            );
                            proj.pop();
                        }
                    }
                }
            }
            ty::TyKind::Tuple(elems) => {
                for (i, elem) in elems.iter().enumerate() {
                    proj.push(ProjKind::Field(i as u32));
                    self.seed_const_value_containers_inner(lhs_local, proj, elem, walk_depth + 1);
                    proj.pop();
                }
            }
            ty::TyKind::Array(elem, _) => {
                if let Some(n) =
                    const_indexable_array_len(self.tcx, self.typing_env, ty, self.expansion_policy)
                {
                    for i in 0..n {
                        proj.push(ProjKind::ConstIndex(i));
                        self.seed_const_value_containers_inner(
                            lhs_local,
                            proj,
                            elem,
                            walk_depth + 1,
                        );
                        proj.pop();
                    }
                }
                proj.push(ProjKind::Index);
                self.seed_const_value_containers_inner(lhs_local, proj, elem, walk_depth + 1);
                proj.pop();
            }
            _ => {}
        }
    }

    /// Returns `true` when `ty` is a composite aggregate type that may carry
    /// nested pointer fields beyond its base slot.
    #[inline]
    fn is_composite_aggregate_ty(ty: ty::Ty<'tcx>) -> bool {
        matches!(
            ty.kind(),
            ty::TyKind::Adt(..)
                | ty::TyKind::Tuple(..)
                | ty::TyKind::Array(..)
                | ty::TyKind::Closure(..)
                | ty::TyKind::Coroutine(..)
                | ty::TyKind::CoroutineClosure(..)
        )
    }

    /// Extract payload `T` from `Option<T>` or `Result<T, E>` (returns `None`
    /// for other types).
    fn extract_option_or_result_payload_ty(&mut self, ty: ty::Ty<'tcx>) -> Option<ty::Ty<'tcx>> {
        let ty::TyKind::Adt(adt, args) = *ty.kind() else {
            return None;
        };
        let p = self.cached_def_path(adt.did());
        if matches!(
            p.as_ref(),
            "core::option::Option"
                | "std::option::Option"
                | "core::result::Result"
                | "std::result::Result"
        ) {
            args.types().next()
        } else {
            None
        }
    }

    /// Store every non-empty field prefix of composite `src_val` (type `raw_ty`)
    /// into `*dst_ptr`. No-op for scalars, references, pointers, and opaque leaves.
    fn emit_aggregate_store_to_ptr(
        &mut self,
        dst_ptr: LocId,
        src_val: LocId,
        raw_ty: ty::Ty<'tcx>,
    ) {
        let ty = crate::util::safe_instantiate_mir_ty(
            self.tcx,
            self.caller,
            self.typing_env,
            raw_ty,
        );
        if !Self::is_composite_aggregate_ty(ty) {
            return;
        }
        let paths = leaf_field_paths_cached(
            self.tcx,
            self.typing_env,
            ty,
            self.arena,
            self.expansion_policy,
            self.leaf_cache,
        );
        emit_aggregate_store_to_ptr_paths(
            self.arena,
            self.constraints,
            &mut self.next_temp,
            self.func,
            self.ctx_id,
            dst_ptr,
            src_val,
            &paths,
        );
    }

    /// Load every non-empty field prefix of composite type `raw_ty` from `*src_ptr`
    /// into `dst_val.prefix` (forwarding into `dest_proj_addr` when projected).
    fn emit_aggregate_load_from_ptr(
        &mut self,
        dst_val: LocId,
        src_ptr: LocId,
        raw_ty: ty::Ty<'tcx>,
        dest_proj_addr: Option<LocId>,
        dest_base_prefix: FieldPath,
    ) {
        let ty = crate::util::safe_instantiate_mir_ty(
            self.tcx,
            self.caller,
            self.typing_env,
            raw_ty,
        );
        if !Self::is_composite_aggregate_ty(ty) {
            return;
        }
        let paths = leaf_field_paths_cached(
            self.tcx,
            self.typing_env,
            ty,
            self.arena,
            self.expansion_policy,
            self.leaf_cache,
        );
        emit_aggregate_load_from_ptr_paths(
            self.arena,
            self.constraints,
            &mut self.next_temp,
            self.func,
            self.ctx_id,
            dst_val,
            src_ptr,
            &paths,
            dest_proj_addr,
            dest_base_prefix,
        );
    }

    /// Swap every non-empty field prefix of composite type `raw_ty` between
    /// `*ptr_a` and `*ptr_b`.
    fn emit_aggregate_swap_ptrs(&mut self, ptr_a: LocId, ptr_b: LocId, raw_ty: ty::Ty<'tcx>) {
        let ty = crate::util::safe_instantiate_mir_ty(
            self.tcx,
            self.caller,
            self.typing_env,
            raw_ty,
        );
        if !Self::is_composite_aggregate_ty(ty) {
            return;
        }
        let paths = leaf_field_paths_cached(
            self.tcx,
            self.typing_env,
            ty,
            self.arena,
            self.expansion_policy,
            self.leaf_cache,
        );
        emit_aggregate_swap_ptrs_paths(
            self.arena,
            self.constraints,
            &mut self.next_temp,
            self.func,
            self.ctx_id,
            ptr_a,
            ptr_b,
            &paths,
        );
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
        if is_pure_field_proj(lhs_proj) {
            let mut p = self.arena.empty_path();
            for e in lhs_proj {
                if let ProjKind::Field(f) = *e {
                    p = self.arena.extend_path(p, ProjElem::Field(f));
                }
            }
            let dst_slot = self.arena.var_ctx_id(self.ctx_id, self.func, lhs_local, p);
            self.constraints.add(Constraint::Copy {
                dst: dst_slot,
                src: value,
            });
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

    /// For aggregate (struct / enum / tuple / fixed-size array) assignments,
    /// additionally propagate each field-path prefix (`y.p ⊇ x.p`, including
    /// stores through `&mut` derefs such as `*slot = taken`). A plain base `Copy`
    /// only carries the base slot's points-to set, which silently drops nested
    /// pointer fields or array elements across moves/returns/stores.
    fn expand_aggregate_copy(
        &mut self,
        place: &Place<'tcx>,
        lhs_proj: &[ProjKind],
        lhs_local: u32,
        op: &Operand<'tcx>,
    ) {
        let ty = place.ty(self.body, self.tcx).ty;
        self.expand_aggregate_copy_ty(ty, lhs_proj, lhs_local, op);
    }

    fn expand_aggregate_copy_ty(
        &mut self,
        raw_ty: ty::Ty<'tcx>,
        lhs_proj: &[ProjKind],
        lhs_local: u32,
        op: &Operand<'tcx>,
    ) {
        let Some(src) = op.place() else {
            return;
        };
        let src_proj = self.place_proj_kinds(&src);
        let src_local = self.read_local(src.local.as_u32());
        if src_local == lhs_local && src_proj.as_slice() == lhs_proj {
            return;
        }
        let ty = crate::util::safe_instantiate_mir_ty(self.tcx, self.caller, self.typing_env, raw_ty);
        if !matches!(
            ty.kind(),
            rustc_middle::ty::TyKind::Adt(..)
                | rustc_middle::ty::TyKind::Tuple(..)
                | rustc_middle::ty::TyKind::Array(..)
                | rustc_middle::ty::TyKind::Closure(..)
                | rustc_middle::ty::TyKind::Coroutine(..)
                | rustc_middle::ty::TyKind::CoroutineClosure(..)
        ) {
            return;
        }

        // Route through `PlaceWalk` (`Constraint::Offset`) whenever `src_proj`
        // or `lhs_proj` contains `Deref`, `Index`, or `ConstIndex`, so the
        // solver's wildcard `Index` <-> `ConstIndex(k)` watchers fire soundly
        // for stack arrays of aggregates as well as heap-dereferenced arrays.
        let src_needs_offset = src_proj
            .iter()
            .any(|e| matches!(e, ProjKind::Deref | ProjKind::Index | ProjKind::ConstIndex(_)));
        let src_prefix: Vec<ProjElem> = if src_needs_offset {
            Vec::new()
        } else {
            src_proj
                .iter()
                .filter_map(|e| match e {
                    ProjKind::Field(f) => Some(ProjElem::Field(*f)),
                    ProjKind::Index => Some(ProjElem::Index),
                    ProjKind::ConstIndex(i) => Some(ProjElem::ConstIndex(*i)),
                    ProjKind::Deref => None,
                })
                .collect()
        };
        let src_addr = if src_needs_offset {
            let mut w = self.walk();
            Some(w.place_addr(src_local, &src_proj))
        } else {
            None
        };
        let lhs_needs_offset = lhs_proj
            .iter()
            .any(|e| matches!(e, ProjKind::Deref | ProjKind::Index | ProjKind::ConstIndex(_)));
        let lhs_prefix: Vec<ProjElem> = if lhs_needs_offset {
            Vec::new()
        } else {
            lhs_proj
                .iter()
                .filter_map(|e| match e {
                    ProjKind::Field(f) => Some(ProjElem::Field(*f)),
                    ProjKind::Index => Some(ProjElem::Index),
                    ProjKind::ConstIndex(i) => Some(ProjElem::ConstIndex(*i)),
                    ProjKind::Deref => None,
                })
                .collect()
        };
        let lhs_addr = if lhs_needs_offset {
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
                        let take = super::loc::FIELD_DEPTH_CAP
                            .saturating_sub(src_prefix.len())
                            .min(tail.len());
                        let mut combined = empty;
                        for pe in &src_prefix[..src_prefix.len().min(super::loc::FIELD_DEPTH_CAP)] {
                            combined = self.arena.extend_path(combined, *pe);
                        }
                        for te in &tail[..take] {
                            combined = self.arena.extend_path(combined, *te);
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
                        let take = super::loc::FIELD_DEPTH_CAP
                            .saturating_sub(lhs_prefix.len())
                            .min(tail.len());
                        let mut combined = empty;
                        for pe in &lhs_prefix[..lhs_prefix.len().min(super::loc::FIELD_DEPTH_CAP)] {
                            combined = self.arena.extend_path(combined, *pe);
                        }
                        for te in &tail[..take] {
                            combined = self.arena.extend_path(combined, *te);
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

    fn process_assignment(
        &mut self,
        place: &Place<'tcx>,
        rvalue: &Rvalue<'tcx>,
        ssa_def: Option<u32>,
    ) {
        let lhs_proj = self.place_proj_kinds(place);
        let lhs_local = if lhs_proj.is_empty() {
            ssa_def.unwrap_or(place.local.as_u32())
        } else {
            // Projected LHS (e.g. `*r = val` or `(*r).f = val`) reads `r` as a pointer.
            self.read_local(place.local.as_u32())
        };
        match rvalue {
            Rvalue::Aggregate(kind, fields) => match &**kind {
                AggregateKind::Closure(def_id, substs) => {
                    self.process_closure_aggregate(
                        lhs_local,
                        &lhs_proj,
                        *def_id,
                        Some(*substs),
                        fields,
                    );
                }
                AggregateKind::Coroutine(def_id, _substs) => {
                    self.process_closure_aggregate(
                        lhs_local,
                        &lhs_proj,
                        *def_id,
                        None,
                        fields,
                    );
                }
                AggregateKind::CoroutineClosure(def_id, _substs) => {
                    let coro_def = self.tcx.coroutine_for_closure(*def_id);
                    self.process_closure_aggregate(
                        lhs_local,
                        &lhs_proj,
                        *def_id,
                        None,
                        fields,
                    );
                    if let Some(heap) = self.closure_envs.get(def_id).and_then(|v| v.last()).copied()
                    {
                        self.closure_envs.entry(coro_def).or_default().push(heap);
                    }
                }
                other => {
                    let lhs_ty = crate::util::safe_instantiate_mir_ty(
                        self.tcx,
                        self.caller,
                        self.typing_env,
                        place.ty(self.body, self.tcx).ty,
                    );
                    self.assign_aggregate(lhs_local, &lhs_proj, lhs_ty, other, fields);
                }
            },
            Rvalue::Ref(_, _, src)
            | Rvalue::RawPtr(_, src)
            | Rvalue::Reborrow(_, _, src) => {
                let proj = self.place_proj_kinds(src);
                let src_local = self.read_local(src.local.as_u32());
                if lhs_proj.is_empty() && is_pure_field_proj(&proj) {
                    let mut p = self.arena.empty_path();
                    for e in &proj {
                        if let ProjKind::Field(f) = *e {
                            p = self.arena.extend_path(p, ProjElem::Field(f));
                        }
                    }
                    let empty = self.arena.empty_path();
                    let dst_slot = self
                        .arena
                        .var_ctx_id(self.ctx_id, self.func, lhs_local, empty);
                    let obj_slot = self.arena.var_ctx_id(self.ctx_id, self.func, src_local, p);
                    self.constraints.add(Constraint::AddressOf {
                        dst: dst_slot,
                        obj: obj_slot,
                    });
                } else {
                    let src_addr = {
                        let mut w = self.walk();
                        w.place_addr(src_local, &proj)
                    };
                    self.store_value(&lhs_proj, lhs_local, src_addr);
                }
            }
            Rvalue::Use(op, _) => {
                if let Some(v) = self.operand_value(op) {
                    self.store_value(&lhs_proj, lhs_local, v);
                } else if let Operand::Constant(c) = op {
                    self.seed_const_value_containers(lhs_local, &lhs_proj, c.ty());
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
                    if let Some((concrete_ty, dyn_ty, field_elems)) =
                        extract_unsize_concrete_ty(self.tcx, self.typing_env, src_ty, dst_ty)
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
                        let mut offset_path = self.arena.empty_path();
                        for elem in field_elems {
                            offset_path = self.arena.extend_path(offset_path, elem);
                        }
                        self.unsize_sites
                            .push((v, concrete_ty, dyn_ty, offset_path));
                    }
                }
                if let Some(v) = val_opt {
                    self.store_value(&lhs_proj, lhs_local, v);
                }
                if is_unsize {
                    self.expand_aggregate_copy(place, &lhs_proj, lhs_local, op);
                }
            }
            Rvalue::WrapUnsafeBinder(op, _) => {
                if let Some(v) = self.operand_value(op) {
                    self.store_value(&lhs_proj, lhs_local, v);
                }
                self.expand_aggregate_copy(place, &lhs_proj, lhs_local, op);
            }
            Rvalue::ThreadLocalRef(def_id) => {
                let key = 0x2000_0000_0000_0000
                    | (((def_id.krate.as_u32() as u64) & 0x00FF_FFFF) << 32)
                    | (def_id.index.as_u32() as u64);
                let empty = self.arena.empty_path();
                let global = self.arena.global(key, empty);
                let tls_ty = crate::util::safe_instantiate_mir_ty(
                    self.tcx,
                    self.caller,
                    self.typing_env,
                    place.ty(self.body, self.tcx).ty,
                );
                let pointee_ty = match *tls_ty.kind() {
                    ty::TyKind::Ref(_, inner, _) | ty::TyKind::RawPtr(inner, _) => inner,
                    _ => tls_ty,
                };
                self.seed_static_container_slots(key, pointee_ty);
                let tmp = self.walk().fresh();
                self.constraints.add(Constraint::AddressOf {
                    dst: tmp,
                    obj: global,
                });
                self.store_value(&lhs_proj, lhs_local, tmp);
            }
            Rvalue::Repeat(op, _) => {
                if let Some(v) = self.operand_value(op) {
                    self.store_value(&lhs_proj, lhs_local, v);
                    let mut idx_proj: SmallVec<[ProjKind; 4]> = SmallVec::from_slice(&lhs_proj);
                    idx_proj.push(ProjKind::Index);
                    self.store_value(&idx_proj, lhs_local, v);
                    let expand_nested = self
                        .expansion_policy
                        .allows_def_for_cir(self.tcx, self.caller.def_id());
                    if expand_nested && let Some(src) = op.place() {
                        let elem_ty = src.ty(self.body, self.tcx).ty;
                        self.expand_aggregate_copy_ty(elem_ty, &idx_proj, lhs_local, op);
                    }
                    let lhs_ty = crate::util::safe_instantiate_mir_ty(
                        self.tcx,
                        self.caller,
                        self.typing_env,
                        place.ty(self.body, self.tcx).ty,
                    );
                    if let Some(n) = const_indexable_array_len(
                        self.tcx,
                        self.typing_env,
                        lhs_ty,
                        self.expansion_policy,
                    ) {
                        for i in 0..n {
                            let mut cproj: SmallVec<[ProjKind; 4]> =
                                SmallVec::from_slice(&lhs_proj);
                            cproj.push(ProjKind::ConstIndex(i));
                            self.store_value(&cproj, lhs_local, v);
                            if expand_nested && let Some(src) = op.place() {
                                let elem_ty = src.ty(self.body, self.tcx).ty;
                                self.expand_aggregate_copy_ty(elem_ty, &cproj, lhs_local, op);
                            }
                        }
                    }
                }
            }
            Rvalue::UnaryOp(_, op) => {
                if let Some(v) = self.operand_value(op) {
                    self.store_value(&lhs_proj, lhs_local, v);
                }
            }
            Rvalue::CopyForDeref(src) | Rvalue::Discriminant(src) => {
                let v = {
                    let proj = self.place_proj_kinds(src);
                    let src_local = self.read_local(src.local.as_u32());
                    let mut w = self.walk();
                    w.place_value(src_local, &proj)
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
        }
    }

    fn assign_aggregate(
        &mut self,
        dst_local: u32,
        lhs_proj: &[ProjKind],
        lhs_ty: ty::Ty<'tcx>,
        kind: &AggregateKind<'tcx>,
        fields: &rustc_index::IndexVec<rustc_abi::FieldIdx, Operand<'tcx>>,
    ) {
        let expand_nested = self
            .expansion_policy
            .allows_def_for_cir(self.tcx, self.caller.def_id());
        // Fat raw-pointer construction (`ptr::slice_from_raw_parts_mut`, etc.):
        // field 0 is the backing data pointer; store it directly at the pointer
        // slot rather than a synthetic `.0` field so `*ptr` dereferences resolve.
        if matches!(kind, AggregateKind::RawPtr(..)) {
            if let Some(data_op) = fields.raw.first()
                && let Some(val) = self.operand_value(data_op)
            {
                self.store_value(lhs_proj, dst_local, val);
            }
            return;
        }
        let is_transparent_wrapper = matches!(
            kind,
            AggregateKind::Adt(did, ..) if {
                let def = self.tcx.adt_def(*did);
                if def.is_union() {
                    true
                } else {
                    let p = self.cached_def_path(*did);
                    is_transparent_wrapper_adt_path(p.as_ref())
                }
            }
        );
        let is_array = matches!(kind, AggregateKind::Array(_));
        let const_arr_len = if is_array {
            const_indexable_array_len(self.tcx, self.typing_env, lhs_ty, self.expansion_policy)
        } else {
            None
        };
        for (i, op) in fields.iter_enumerated() {
            let Some(value) = self.operand_value(op) else {
                continue;
            };
            let mut proj: SmallVec<[ProjKind; 4]> = SmallVec::from_slice(lhs_proj);
            if is_array {
                let idx = i.as_u32();
                if const_arr_len.is_some_and(|n| idx < n) {
                    proj.push(ProjKind::ConstIndex(idx));
                } else {
                    proj.push(ProjKind::Index);
                }
            } else if !is_transparent_wrapper {
                proj.push(ProjKind::Field(i.as_u32()));
            }
            self.store_value(&proj, dst_local, value);
            if expand_nested && let Some(src) = op.place() {
                let field_ty = src.ty(self.body, self.tcx).ty;
                self.expand_aggregate_copy_ty(field_ty, &proj, dst_local, op);
            }
        }
    }

    fn process_closure_aggregate(
        &mut self,
        dst_local: u32,
        lhs_proj: &[ProjKind],
        def_id: DefId,
        closure_substs: Option<GenericArgs<'tcx>>,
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
                    rustc_middle::ty::TyKind::Adt(..)
                        | rustc_middle::ty::TyKind::Tuple(..)
                        | rustc_middle::ty::TyKind::Array(..)
                        | rustc_middle::ty::TyKind::Closure(..)
                        | rustc_middle::ty::TyKind::Coroutine(..)
                        | rustc_middle::ty::TyKind::CoroutineClosure(..)
                ) {
                    let base_proj = self.place_proj_kinds(&place);
                    let needs_offset = base_proj.iter().any(|k| {
                        matches!(
                            k,
                            ProjKind::Deref | ProjKind::Index | ProjKind::ConstIndex(_)
                        )
                    });
                    let mut base_path = empty;
                    if !needs_offset {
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
                                ProjKind::ConstIndex(ci) => {
                                    base_path = self
                                        .arena
                                        .extend_path(base_path, ProjElem::ConstIndex(ci));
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
                    let mut seen_prefixes: FxHashSet<FieldPath> = FxHashSet::default();
                    let place_local = self.read_local(place.local.as_u32());
                    for p in paths {
                        let elems: Vec<ProjElem> = self.arena.path(p).to_vec();
                        let mut prefix = empty;
                        for e in elems {
                            prefix = self.arena.extend_path(prefix, e);
                            if !seen_prefixes.insert(prefix) {
                                continue;
                            }
                            let combined = self.extend_path_with(field_path, prefix);
                            self.closure_env_paths
                                .entry(def_id)
                                .or_default()
                                .push(combined);
                            if let Some(dst) = self.arena.project(clo_heap, combined) {
                                let src = if !needs_offset {
                                    let src_path = self.extend_path_with(base_path, prefix);
                                    self.arena.var_ctx_id(
                                        self.ctx_id,
                                        self.func,
                                        place_local,
                                        src_path,
                                    )
                                } else {
                                    let mut full_proj: SmallVec<[ProjKind; 8]> =
                                        SmallVec::from_slice(&base_proj);
                                    for &pe in self.arena.path(prefix) {
                                        match pe {
                                            ProjElem::Field(f) => full_proj.push(ProjKind::Field(f)),
                                            ProjElem::Index => full_proj.push(ProjKind::Index),
                                            ProjElem::ConstIndex(ci) => {
                                                full_proj.push(ProjKind::ConstIndex(ci))
                                            }
                                            ProjElem::Deref => full_proj.push(ProjKind::Deref),
                                        }
                                    }
                                    self.walk().place_value(place_local, &full_proj)
                                };
                                self.constraints.add(Constraint::Copy { dst, src });
                            }
                        }
                    }
                }
            }
        }

        // Store the closure/coroutine heap address into the full LHS place
        // (honoring projected destinations like `s.cb = || ...` or coroutine
        // saved-local slots `((*_1.0) as variant#N).k = {coroutine}(...)`).
        if lhs_proj.is_empty() {
            let dst_slot = self
                .arena
                .var_ctx_id(self.ctx_id, self.func, dst_local, empty);
            self.constraints.add(Constraint::AddressOf {
                dst: dst_slot,
                obj: clo_heap,
            });
        } else {
            let clo_addr = self.walk().fresh();
            self.constraints.add(Constraint::AddressOf {
                dst: clo_addr,
                obj: clo_heap,
            });
            self.store_value(lhs_proj, dst_local, clo_addr);
        }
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
                let place_local = self.read_local(place.local.as_u32());
                let mut w = self.walk();
                w.place_addr(place_local, &dtor_proj)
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
                future_extra_derefs: 0,
                bb,
                dest,
                dest_proj_addr: None,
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
        ssa_def: Option<u32>,
        registry: &ModelRegistry,
    ) {
        let (dest, dest_proj_addr) = {
            let proj = self.place_proj_kinds(destination);
            if proj.is_empty() {
                let empty = self.arena.empty_path();
                let dst_local = ssa_def.unwrap_or(destination.local.as_u32());
                (
                    self.arena
                        .var_ctx_id(self.ctx_id, self.func, dst_local, empty),
                    None,
                )
            } else {
                // Projected destination (`(*p).f = call()`, async coroutine
                // saved locals): route through a fresh temp value node stored
                // back through `addr`, and keep `addr` so `.0` / `.0.1` slots
                // populated by `Option`/`Result` models are also forwarded.
                let (addr, temp) = {
                    let dst_local = self.read_local(destination.local.as_u32());
                    let mut w = self.walk();
                    let addr = w.place_addr(dst_local, &proj);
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
            arg_nodes.push(self.operand_arg_value(&a.node));
            let arg_ty = crate::util::safe_instantiate_mir_ty(self.tcx, self.caller, self.typing_env, a.node.ty(self.body, self.tcx));
            let is_mut = matches!(
                arg_ty.kind(),
                ty::Ref(_, _, rustc_middle::mir::Mutability::Mut)
                    | ty::RawPtr(_, rustc_middle::mir::Mutability::Mut)
            );
            mut_ref_args.push(is_mut);
        }

        // Monomorphize the callee type in the caller's context (mirrors the
        // call-graph construction) so generic calls resolve correctly.
        let func_ty = crate::util::safe_instantiate_mir_ty(
            self.tcx,
            self.caller,
            self.typing_env,
            callee.ty(self.body, self.tcx),
        );
        let direct_callee_info = if let ty::FnDef(def_id, substs) = *func_ty.kind() {
            let substs = substs.skip_binder();
            let def_path = self.cached_def_path(def_id);
            // Resolve trait associated items (e.g. `Index::index`, `Deref::deref`,
            // `Clone::clone`, `Iterator::next`) BEFORE `ModelRegistry` so user
            // trait impls run their real MIR bodies rather than being hijacked by
            // stdlib call models.
            let is_expanded_user_fn = self.expansion_policy.allows_def_for_cir(self.tcx, def_id)
                || (self.tcx.trait_of_assoc(def_id).is_some()
                    && crate::util::safe_resolve_instance(
                        self.tcx,
                        self.typing_env,
                        def_id,
                        substs,
                    )
                    .is_some_and(|inst| {
                        matches!(inst.def, ty::InstanceKind::Item(_))
                            && self.tcx.is_mir_available(inst.def_id())
                            && self
                                .expansion_policy
                                .allows_def_for_cir(self.tcx, inst.def_id())
                    }));
            Some((def_id, substs, def_path, is_expanded_user_fn))
        } else {
            None
        };
        let outer_is_expanded_user_fn =
            direct_callee_info.as_ref().is_some_and(|(_, _, _, u)| *u);
        let outer_path_opt: Option<&str> = direct_callee_info
            .as_ref()
            .map(|(_, _, p, _)| p.as_ref());

        // Closures, coroutines, and non-expanded `FnDef` callbacks passed to
        // spawn/init/combinator APIs (`tokio::spawn`, `thread::spawn`, `OnceLock`,
        // `Entry::or_insert_with`, `Option/Result::{map, and_then}`,
        // `RefCell::replace_with`, `AtomicPtr::fetch_update`, `Guard/Ref::map`,
        // `Condvar::wait_while`) are queued with a fresh return node (plus `.0`
        // payload slot) and any combinator receiver payload (`_2` for closures,
        // `_1` for `FnDef`). Note that ZST non-capturing closures and `FnDef`
        // items may have `arg_nodes[i] == None`, so match on `arg_ty` directly.
        let mut closure_arg_ret: Option<LocId> = None;
        let mut closure_arg_ret_f0: Option<LocId> = None;
        let mut closure_arg_ret_ty: Option<ty::Ty<'tcx>> = None;
        let mut closure_arg_ret_in_f0 = false;
        for (i, a) in args.iter().enumerate() {
            let arg_ty = crate::util::safe_instantiate_mir_ty(
                self.tcx,
                self.caller,
                self.typing_env,
                a.node.ty(self.body, self.tcx),
            );
            enum CallableArg<'tcx> {
                Closure(DefId, GenericArgs<'tcx>, ty::Ty<'tcx>),
                Coroutine(DefId, GenericArgs<'tcx>, ty::Ty<'tcx>),
                FnDef(DefId, GenericArgs<'tcx>, ty::Ty<'tcx>),
            }
            let callable = match *arg_ty.kind() {
                ty::Closure(def, substs) => {
                    let out_ty = crate::util::safe_normalize_ty(
                        self.tcx,
                        self.typing_env,
                        ty::Unnormalized::new_wip(
                            substs.as_closure().sig().output().skip_binder(),
                        ),
                    );
                    Some(CallableArg::Closure(def, substs, out_ty))
                }
                ty::Coroutine(def, substs) => {
                    let out_ty = crate::util::safe_normalize_ty(
                        self.tcx,
                        self.typing_env,
                        ty::Unnormalized::new_wip(substs.as_coroutine().return_ty()),
                    );
                    Some(CallableArg::Coroutine(def, substs, out_ty))
                }
                ty::CoroutineClosure(def, substs) => {
                    let out_ty = crate::util::safe_normalize_ty(
                        self.tcx,
                        self.typing_env,
                        ty::Unnormalized::new_wip(
                            substs
                                .as_coroutine_closure()
                                .coroutine_closure_sig()
                                .skip_binder()
                                .return_ty,
                        ),
                    );
                    Some(CallableArg::Coroutine(def, substs, out_ty))
                }
                ty::FnDef(def, substs)
                    if !outer_is_expanded_user_fn
                        && self
                            .expansion_policy
                            .allows_closure_or_fn_target(self.tcx, def)
                        && !substs.has_non_region_param() =>
                {
                    let substs = substs.skip_binder();
                    let fn_sig = crate::util::safe_normalize_ty(
                        self.tcx,
                        self.typing_env,
                        self.tcx.fn_sig(def).instantiate(self.tcx, substs),
                    );
                    let out_ty = fn_sig.output().skip_binder();
                    Some(CallableArg::FnDef(def, substs, out_ty))
                }
                _ => None,
            };
            let Some(callable) = callable else {
                continue;
            };
            let (cb_def, cb_substs, cb_ret_ty, is_fndef, is_coro) = match callable {
                CallableArg::Closure(d, s, t) => (d, s, t, false, false),
                CallableArg::Coroutine(d, s, t) => (d, s, t, false, true),
                CallableArg::FnDef(d, s, t) => (d, s, t, true, false),
            };
            let payload = outer_path_opt.and_then(|op| {
                self.compute_combinator_payload_for_arg(op, i, args, &arg_nodes)
            });
            let mut cb_args: SmallVec<[Option<LocId>; 4]> = SmallVec::new();
            if is_fndef {
                if let Some(p) = payload {
                    cb_args.push(Some(p));
                }
            } else {
                // Slot 0 is the closure/coroutine environment (`Some(clo_obj)` or
                // `None` for zero-sized non-capturing closure constants); slot 1
                // binds `_2` (the first user parameter) for value-passing combinators.
                cb_args.push(arg_nodes.get(i).copied().flatten());
                if let Some(p) = payload {
                    cb_args.push(Some(p));
                }
            }

            self.call_counter += 1;
            let empty = self.arena.empty_path();
            let clo_ret_base = self.next_temp;
            self.next_temp += 1;
            let clo_ret = self
                .arena
                .var_ctx_id(self.ctx_id, self.func, clo_ret_base, empty);
            let f0 = self.arena.extend_path(empty, ProjElem::Field(0));
            let this_f0 = self.arena.project(clo_ret, f0);
            if closure_arg_ret.is_none() {
                closure_arg_ret = Some(clo_ret);
                closure_arg_ret_f0 = this_f0;
                closure_arg_ret_ty = Some(cb_ret_ty);
                closure_arg_ret_in_f0 = is_coro;
            } else if let Some(primary_ret) = closure_arg_ret {
                // Multi-callback calls (e.g. `Option::map_or_else(default_f, f)`):
                // union every callback's return value (and aggregate fields) into
                // the primary `closure_arg_ret`.
                self.constraints.add(Constraint::Copy {
                    dst: primary_ret,
                    src: clo_ret,
                });
                if let (Some(pf0), Some(tf0)) = (closure_arg_ret_f0, this_f0) {
                    self.constraints.add(Constraint::Copy { dst: pf0, src: tf0 });
                }
                self.copy_aggregate_slot_prefixes(primary_ret, clo_ret, cb_ret_ty);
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
                callee: Some((cb_def, cb_substs)),
                callee_node: None,
                is_fn_trait_call: false,
                future_extra_derefs: 0,
                bb,
                dest: clo_ret,
                dest_proj_addr: None,
                args: cb_args,
                mut_ref_args: smallvec::smallvec![],
                fresh_heap: clo_fresh,
            });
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

        if let Some((def_id, substs, def_path, is_expanded_user_fn)) = direct_callee_info {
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
                let box_ty = destination.ty(self.body, self.tcx).ty;
                let box_ty = crate::util::safe_instantiate_mir_ty(self.tcx, self.caller, self.typing_env, box_ty);
                let box_paths = leaf_field_paths_cached(
                    self.tcx,
                    self.typing_env,
                    box_ty,
                    self.arena,
                    self.expansion_policy,
                    self.leaf_cache,
                );
                let mut seen_box_prefix: FxHashSet<FieldPath> = FxHashSet::default();
                for p in box_paths {
                    let elems: Vec<ProjElem> = self.arena.path(p).to_vec();
                    let mut prefix = self.arena.empty_path();
                    for e in elems {
                        prefix = self.arena.extend_path(prefix, e);
                        if !seen_box_prefix.insert(prefix) {
                            continue;
                        }
                        if let Some(dest_field) = self.arena.project(dest, prefix) {
                            self.constraints.add(Constraint::AddressOf {
                                dst: dest_field,
                                obj: fresh_heap,
                            });
                            self.forward_dest_prefix_to_proj_addr(dest_proj_addr, dest, prefix);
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

            let method = def_path.rsplit("::").next().unwrap_or("");
            let is_mem_or_ptr_replace = is_mem_or_ptr_replace_path(def_path.as_ref(), method);
            let is_mem_take =
                def_path.as_ref() == "core::mem::take" || def_path.as_ref() == "std::mem::take";
            let is_ptr_read_any = (def_path.starts_with("core::ptr::")
                || def_path.starts_with("std::ptr::"))
                && matches!(method, "read" | "read_volatile" | "read_unaligned");
            if (is_mem_or_ptr_replace || is_mem_take || is_ptr_read_any)
                && let Some(Some(arg0)) = arg_nodes.first().copied()
            {
                self.constraints.add(Constraint::Load {
                    dst: dest,
                    src: arg0,
                });
                let ret_ty = destination.ty(self.body, self.tcx).ty;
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
                let arg1 = if is_mem_or_ptr_replace {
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
                            self.forward_dest_prefix_to_proj_addr(dest_proj_addr, dest, prefix);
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

            // `core::mem::swap` / `core::ptr::swap` / `core::ptr::swap_nonoverlapping`
            // / inherent `(*mut T)::swap` / `NonNull::swap`:
            // swap `*arg0` and `*arg1` field-wise (base + every prefix of pointee `T`).
            let is_mem_or_ptr_swap = is_mem_or_ptr_swap_path(def_path.as_ref(), method);
            if is_mem_or_ptr_swap
                && let (Some(Some(arg0)), Some(Some(arg1))) =
                    (arg_nodes.first().copied(), arg_nodes.get(1).copied())
            {
                let v0 = self.walk().fresh();
                let v1 = self.walk().fresh();
                self.constraints.add(Constraint::Load { dst: v0, src: arg0 });
                self.constraints.add(Constraint::Load { dst: v1, src: arg1 });
                self.constraints.add(Constraint::Store { dst: arg0, src: v1 });
                self.constraints.add(Constraint::Store { dst: arg1, src: v0 });
                let pointee_ty =
                    self.peel_ptr_or_nonnull_pointee_ty(args[0].node.ty(self.body, self.tcx));
                self.emit_aggregate_swap_ptrs(arg0, arg1, pointee_ty);
                return;
            }

            // `core::ptr::{write, write_volatile, write_unaligned}(dst, src)`:
            // store `src` and every field-path prefix of `src` into `*dst`.
            let is_ptr_write_any = (def_path.starts_with("core::ptr::")
                || def_path.starts_with("std::ptr::"))
                && matches!(method, "write" | "write_volatile" | "write_unaligned");
            if is_ptr_write_any
                && let (Some(Some(dst_ptr)), Some(Some(src_val))) =
                    (arg_nodes.first().copied(), arg_nodes.get(1).copied())
            {
                self.constraints.add(Constraint::Store {
                    dst: dst_ptr,
                    src: src_val,
                });
                let val_ty = crate::util::safe_instantiate_mir_ty(
                    self.tcx,
                    self.caller,
                    self.typing_env,
                    args[1].node.ty(self.body, self.tcx),
                );
                let paths = leaf_field_paths_cached(
                    self.tcx,
                    self.typing_env,
                    val_ty,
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
                        if let Some(src_f) = self.arena.project(src_val, prefix) {
                            let dst_f = self.walk().fresh();
                            self.constraints.add(Constraint::Offset {
                                dst: dst_f,
                                src: dst_ptr,
                                suffix: prefix,
                            });
                            self.constraints.add(Constraint::Store {
                                dst: dst_f,
                                src: src_f,
                            });
                        }
                    }
                }
                return;
            }

            // `core::ptr::{copy, copy_nonoverlapping}(src, dst, count)`:
            // copy `*src` (and every prefix of pointee `T`) into `*dst`.
            let is_ptr_copy_any = (def_path.starts_with("core::ptr::")
                || def_path.starts_with("std::ptr::"))
                && matches!(method, "copy" | "copy_nonoverlapping");
            if is_ptr_copy_any
                && let (Some(Some(src_ptr)), Some(Some(dst_ptr))) =
                    (arg_nodes.first().copied(), arg_nodes.get(1).copied())
            {
                let v = self.walk().fresh();
                self.constraints.add(Constraint::Load { dst: v, src: src_ptr });
                self.constraints.add(Constraint::Store { dst: dst_ptr, src: v });
                let pointee_ty =
                    self.peel_ptr_or_nonnull_pointee_ty(args[0].node.ty(self.body, self.tcx));
                let paths = leaf_field_paths_cached(
                    self.tcx,
                    self.typing_env,
                    pointee_ty,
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
                        let (s_f, d_f, lv) = {
                            let mut w = self.walk();
                            (w.fresh(), w.fresh(), w.fresh())
                        };
                        self.constraints.add(Constraint::Offset {
                            dst: s_f,
                            src: src_ptr,
                            suffix: prefix,
                        });
                        self.constraints.add(Constraint::Offset {
                            dst: d_f,
                            src: dst_ptr,
                            suffix: prefix,
                        });
                        self.constraints.add(Constraint::Load { dst: lv, src: s_f });
                        self.constraints.add(Constraint::Store { dst: d_f, src: lv });
                    }
                }
                return;
            }

            // `?` operator (`core::ops::try_trait::Try::branch(arg0) -> ControlFlow<B, C>`):
            // propagate `Option::Some` / `Result::Ok` payload (`arg0.0` and fallback
            // `arg0`) and all nested prefixes into `ControlFlow::Continue` (`dest.0`).
            let is_try_branch = matches!(
                def_path.as_ref(),
                "core::ops::try_trait::Try::branch" | "std::ops::Try::branch"
            ) || (def_path.contains("try_trait::") && method == "branch");
            if is_try_branch
                && let Some(Some(arg0)) = arg_nodes.first().copied()
            {
                let empty = self.arena.empty_path();
                let field0 = self.arena.extend_path(empty, ProjElem::Field(0));
                self.constraints.add(Constraint::Copy { dst: dest, src: arg0 });
                let arg0_f0 = self.arena.project(arg0, field0);
                let dest_f0 = self.arena.project(dest, field0);
                if let Some(df0) = dest_f0 {
                    self.constraints.add(Constraint::Copy { dst: df0, src: arg0 });
                    if let Some(af0) = arg0_f0 {
                        self.constraints.add(Constraint::Copy { dst: df0, src: af0 });
                    }
                    self.forward_dest_prefix_to_proj_addr(dest_proj_addr, dest, field0);
                }
                let ret_ty = crate::util::safe_instantiate_mir_ty(
                    self.tcx,
                    self.caller,
                    self.typing_env,
                    destination.ty(self.body, self.tcx).ty,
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
                            self.forward_dest_prefix_to_proj_addr(dest_proj_addr, dest, prefix);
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
                && matches!(
                    method,
                    "unwrap"
                        | "expect"
                        | "ok"
                        | "unwrap_unchecked"
                        | "unwrap_or"
                        | "unwrap_or_else"
                        | "unwrap_or_default"
                        | "unwrap_err"
                        | "expect_err"
                )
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
                let alt_val = if method == "unwrap_or" {
                    arg_nodes.get(1).copied().flatten()
                } else if method == "unwrap_or_else" {
                    closure_arg_ret
                } else {
                    None
                };
                if let Some(alt) = alt_val {
                    self.constraints.add(Constraint::Copy { dst: dest, src: alt });
                }
                let ret_ty = destination.ty(self.body, self.tcx).ty;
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
                            if let Some(alt) = alt_val
                                && let Some(alt_f) = self.arena.project(alt, prefix)
                            {
                                self.constraints.add(Constraint::Copy {
                                    dst: dst_f,
                                    src: alt_f,
                                });
                            }
                            self.forward_dest_prefix_to_proj_addr(dest_proj_addr, dest, prefix);
                        }
                    }
                }
                return;
            }

            // `Option::{as_ref, as_mut, as_deref, as_deref_mut, take, replace}` and
            // `Result::{as_ref, as_mut, as_deref, as_deref_mut}`:
            if is_result_or_option
                && matches!(
                    method,
                    "as_ref" | "as_mut" | "as_deref" | "as_deref_mut" | "take" | "replace"
                )
                && let Some(Some(arg0)) = arg_nodes.first().copied()
            {
                let empty = self.arena.empty_path();
                let field0 = self.arena.extend_path(empty, ProjElem::Field(0));
                let addr_f0 = self.walk().fresh();
                self.constraints.add(Constraint::Offset {
                    dst: addr_f0,
                    src: arg0,
                    suffix: field0,
                });
                let dest_f0 = self.arena.project(dest, field0);
                if matches!(method, "as_ref" | "as_mut") {
                    if let Some(df0) = dest_f0 {
                        self.constraints.add(Constraint::Copy {
                            dst: df0,
                            src: addr_f0,
                        });
                        self.forward_dest_prefix_to_proj_addr(dest_proj_addr, dest, field0);
                    }
                } else if matches!(method, "as_deref" | "as_deref_mut") {
                    if let Some(df0) = dest_f0 {
                        self.constraints.add(Constraint::Load {
                            dst: df0,
                            src: addr_f0,
                        });
                        self.forward_dest_prefix_to_proj_addr(dest_proj_addr, dest, field0);
                    }
                } else {
                    // `Option::{take, replace}(&mut self, ...) -> Option<T>`:
                    // propagate both base slot and every composite field prefix
                    // of payload `T` between `*addr_f0` and `dest.0` / `val`.
                    self.constraints.add(Constraint::Load {
                        dst: dest,
                        src: arg0,
                    });
                    let ret_ty = crate::util::safe_instantiate_mir_ty(
                        self.tcx,
                        self.caller,
                        self.typing_env,
                        destination.ty(self.body, self.tcx).ty,
                    );
                    let payload_ty = self.extract_option_or_result_payload_ty(ret_ty);
                    if let Some(df0) = dest_f0 {
                        self.constraints.add(Constraint::Load {
                            dst: df0,
                            src: addr_f0,
                        });
                        self.forward_dest_prefix_to_proj_addr(dest_proj_addr, dest, field0);
                        if let Some(pt) = payload_ty {
                            self.emit_aggregate_load_from_ptr(
                                df0,
                                addr_f0,
                                pt,
                                dest_proj_addr,
                                field0,
                            );
                        }
                    }
                    if method == "replace"
                        && let Some(Some(val)) = arg_nodes.get(1).copied()
                    {
                        self.constraints.add(Constraint::Store {
                            dst: addr_f0,
                            src: val,
                        });
                        if let Some(pt) = payload_ty {
                            self.emit_aggregate_store_to_ptr(addr_f0, val, pt);
                        }
                    }
                }
                return;
            }

            // `Option/Result::{map, and_then, map_or, map_or_else}`: forward
            // callback return value (plus composite fields and `default` arg for
            // `map_or`) into `dest` and `dest.0` (`Some`/`Ok` payload).
            if is_result_or_option
                && matches!(method, "map" | "and_then" | "map_or" | "map_or_else")
                && let Some(clo_ret) = closure_arg_ret
            {
                let empty = self.arena.empty_path();
                let field0 = self.arena.extend_path(empty, ProjElem::Field(0));
                let ret_ty = crate::util::safe_instantiate_mir_ty(
                    self.tcx,
                    self.caller,
                    self.typing_env,
                    destination.ty(self.body, self.tcx).ty,
                );
                self.constraints.add(Constraint::Copy {
                    dst: dest,
                    src: clo_ret,
                });
                if matches!(method, "map_or" | "map_or_else") {
                    if method == "map_or"
                        && let Some(Some(def_val)) = arg_nodes.get(1).copied()
                    {
                        self.constraints.add(Constraint::Copy {
                            dst: dest,
                            src: def_val,
                        });
                        self.copy_aggregate_slot_prefixes_with_proj(
                            dest,
                            def_val,
                            ret_ty,
                            dest_proj_addr,
                            empty,
                        );
                    }
                    self.copy_aggregate_slot_prefixes_with_proj(
                        dest,
                        clo_ret,
                        ret_ty,
                        dest_proj_addr,
                        empty,
                    );
                } else {
                    if let Some(df0) = self.arena.project(dest, field0) {
                        self.constraints.add(Constraint::Copy {
                            dst: df0,
                            src: clo_ret,
                        });
                        if let Some(cf0) = closure_arg_ret_f0 {
                            self.constraints.add(Constraint::Copy { dst: df0, src: cf0 });
                        }
                        self.forward_dest_prefix_to_proj_addr(dest_proj_addr, dest, field0);
                        if method == "map"
                            && let Some(payload_ty) =
                                self.extract_option_or_result_payload_ty(ret_ty)
                        {
                            self.copy_aggregate_slot_prefixes_with_proj(
                                df0,
                                clo_ret,
                                payload_ty,
                                dest_proj_addr,
                                field0,
                            );
                        }
                    }
                    if method == "and_then" {
                        self.copy_aggregate_slot_prefixes_with_proj(
                            dest,
                            clo_ret,
                            ret_ty,
                            dest_proj_addr,
                            empty,
                        );
                    }
                }
                return;
            }

            let model_idx = if is_expanded_user_fn {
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
                let (dest_field0, dest_field1, dest_field0_1, f0_path, f1_path, f0_1_path) =
                    if registry.needs_dest_fields(idx) {
                        let empty = self.arena.empty_path();
                        let f0 = self.arena.extend_path(empty, ProjElem::Field(0));
                        let f1 = self.arena.extend_path(empty, ProjElem::Field(1));
                        let f0_1 = self.arena.extend_path(f0, ProjElem::Field(1));
                        (
                            self.arena.project(dest, f0),
                            self.arena.project(dest, f1),
                            self.arena.project(dest, f0_1),
                            Some(f0),
                            Some(f1),
                            Some(f0_1),
                        )
                    } else {
                        (None, None, None, None, None, None)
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
                    // By-value arrays (`for x in [a, b]` -> `IntoIterator::into_iter(arr)`):
                    // elements live at `V_arr[0]`, `V_arr[1]`, ... while `pts(V_arr) == ∅`.
                    // Emit `AddressOf(tmp, V_arr)` + `Offset(elem_addr, tmp, [Index])` so
                    // wildcard `[Index]` watchers collect every `ConstIndex` element.
                    let arg0_is_by_value_array = args.first().is_some_and(|a| {
                        let ty = crate::util::safe_instantiate_mir_ty(
                            self.tcx,
                            self.caller,
                            self.typing_env,
                            a.node.ty(self.body, self.tcx),
                        );
                        matches!(ty.kind(), ty::TyKind::Array(..))
                    });
                    if arg0_is_by_value_array {
                        let arr_addr = self.walk().fresh();
                        self.constraints.add(Constraint::AddressOf {
                            dst: arr_addr,
                            obj: container_arg,
                        });
                        self.constraints.add(Constraint::Offset {
                            dst: elem_addr,
                            src: arr_addr,
                            suffix: idx_path,
                        });
                    }
                    Some(elem_addr)
                } else {
                    None
                };
                let fresh_heap_elem_addr = if registry.needs_fresh_heap_elem_addr(idx) {
                    let empty = self.arena.empty_path();
                    let idx_path = self.arena.extend_path(empty, ProjElem::Index);
                    let (heap_ptr, elem_addr) = {
                        let mut w = self.walk();
                        (w.fresh(), w.fresh())
                    };
                    self.constraints.add(Constraint::AddressOf {
                        dst: heap_ptr,
                        obj: fresh_heap,
                    });
                    self.constraints.add(Constraint::Offset {
                        dst: elem_addr,
                        src: heap_ptr,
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
                let swap_temps = if registry.needs_swap_temps(idx) {
                    let mut w = self.walk();
                    Some([w.fresh(), w.fresh(), w.fresh()])
                } else {
                    None
                };
                let nodes = CallNodes {
                    dest,
                    dest_field0,
                    dest_field1,
                    dest_field0_1,
                    container_elem_addr,
                    fresh_heap_elem_addr,
                    deref_arg0,
                    swap_temps,
                    closure_arg_ret,
                    closure_arg_ret_f0,
                    args: arg_nodes,
                    mut_ref_args,
                    fresh_heap,
                    fresh_ptr: None,
                };
                registry.emit_by_index(idx, &nodes, self.constraints);
                let agg_spec = registry.aggregate_spec(idx);
                if agg_spec.store.is_some() || agg_spec.load.is_some() || agg_spec.swap_cells {
                    self.apply_model_aggregate_spec(
                        agg_spec,
                        &nodes,
                        args,
                        destination,
                        method,
                        closure_arg_ret_ty,
                        closure_arg_ret_in_f0,
                        dest_proj_addr,
                        f0_path,
                        f0_1_path,
                    );
                }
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
                    if let (Some(f1), Some(f1_p)) = (nodes.dest_field1, f1_path) {
                        let addr_f1 = self.walk().fresh();
                        self.constraints.add(Constraint::Offset {
                            dst: addr_f1,
                            src: addr,
                            suffix: f1_p,
                        });
                        self.constraints.add(Constraint::Store {
                            dst: addr_f1,
                            src: f1,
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
                future_extra_derefs: 0,
                bb,
                dest,
                dest_proj_addr,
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
                future_extra_derefs: 0,
                bb,
                dest,
                dest_proj_addr,
                args: arg_nodes,
                mut_ref_args,
                fresh_heap,
            });
        }
    }

    /// Peel `&T`, `&mut T`, `*const T`, `*mut T`, or `NonNull<T>` to its inner
    /// pointee type `T`.
    fn peel_ptr_or_nonnull_pointee_ty(&mut self, raw_ty: ty::Ty<'tcx>) -> ty::Ty<'tcx> {
        let ty = crate::util::safe_instantiate_mir_ty(
            self.tcx,
            self.caller,
            self.typing_env,
            raw_ty,
        );
        match *ty.kind() {
            ty::Ref(_, inner, _) | ty::RawPtr(inner, _) => inner,
            ty::Adt(adt, args) => {
                let p = self.cached_def_path(adt.did());
                if p.starts_with("core::ptr::non_null::NonNull")
                    || p.starts_with("std::ptr::NonNull")
                    || p.starts_with("core::ptr::NonNull")
                {
                    args.types().next().unwrap_or(ty)
                } else {
                    ty
                }
            }
            _ => ty,
        }
    }

    /// Copy every non-empty field-path prefix of composite type `raw_ty` from
    /// `src` into `dst`.
    fn copy_aggregate_slot_prefixes(&mut self, dst: LocId, src: LocId, raw_ty: ty::Ty<'tcx>) {
        let empty = self.arena.empty_path();
        self.copy_aggregate_slot_prefixes_with_proj(dst, src, raw_ty, None, empty);
    }

    /// Copy every non-empty field-path prefix of composite type `raw_ty` from
    /// `src` into `dst`, forwarding each copied slot to
    /// `(*dest_proj_addr).(dest_base_prefix ++ prefix)` when projected.
    fn copy_aggregate_slot_prefixes_with_proj(
        &mut self,
        dst: LocId,
        src: LocId,
        raw_ty: ty::Ty<'tcx>,
        dest_proj_addr: Option<LocId>,
        dest_base_prefix: FieldPath,
    ) {
        let ty = crate::util::safe_instantiate_mir_ty(
            self.tcx,
            self.caller,
            self.typing_env,
            raw_ty,
        );
        if !Self::is_composite_aggregate_ty(ty) {
            return;
        }
        let paths = leaf_field_paths_cached(
            self.tcx,
            self.typing_env,
            ty,
            self.arena,
            self.expansion_policy,
            self.leaf_cache,
        );
        let empty = self.arena.empty_path();
        let mut seen: FxHashSet<FieldPath> = FxHashSet::default();
        for p in paths {
            let elems: SmallVec<[ProjElem; 8]> = SmallVec::from_slice(self.arena.path(p));
            let mut prefix = empty;
            for e in elems {
                prefix = self.arena.extend_path(prefix, e);
                if !seen.insert(prefix) {
                    continue;
                }
                if let (Some(dst_f), Some(src_f)) =
                    (self.arena.project(dst, prefix), self.arena.project(src, prefix))
                {
                    self.constraints.add(Constraint::Copy {
                        dst: dst_f,
                        src: src_f,
                    });
                    if let Some(addr) = dest_proj_addr {
                        let full_prefix = self.extend_path_with(dest_base_prefix, prefix);
                        let addr_f = self.walk().fresh();
                        self.constraints.add(Constraint::Offset {
                            dst: addr_f,
                            src: addr,
                            suffix: full_prefix,
                        });
                        self.constraints.add(Constraint::Store {
                            dst: addr_f,
                            src: dst_f,
                        });
                    }
                }
            }
        }
    }

    /// Derive the receiver payload node passed as the callback's first user
    /// parameter (`_2` for closures, `_1` for `FnDef`) on known value-passing
    /// standard-library combinators:
    /// - `Option/Result::{map, and_then, map_or, map_or_else, map_err, or_else, unwrap_or_else}`
    /// - `RefCell::replace_with(&self, f: impl FnOnce(&mut T) -> T)`
    /// - `AtomicPtr::fetch_update(&self, _, _, f: impl FnMut(*mut T) -> Option<*mut T>)`
    /// - `MutexGuard`/`RwLock*Guard`/`Mapped*Guard`/`Ref`/`RefMut` `::{map, try_map, filter_map}`
    /// - `Condvar::{wait_while, wait_timeout_while}`
    fn compute_combinator_payload_for_arg(
        &mut self,
        outer_path: &str,
        cb_arg_idx: usize,
        args: &[Spanned<Operand<'tcx>>],
        arg_nodes: &[Option<LocId>],
    ) -> Option<LocId> {
        let method = outer_path.rsplit("::").next().unwrap_or("");
        let is_result_or_option = outer_path.starts_with("core::result::Result")
            || outer_path.starts_with("std::result::Result")
            || outer_path.starts_with("core::option::Option")
            || outer_path.starts_with("std::option::Option");
        if is_result_or_option {
            let expected_cb_idx = match method {
                "map" | "and_then" | "map_err" | "or_else" | "unwrap_or_else" => 1,
                "map_or" | "map_or_else" => 2,
                _ => return None,
            };
            if cb_arg_idx != expected_cb_idx {
                return None;
            }
            let arg0 = arg_nodes.first().copied().flatten()?;
            let empty = self.arena.empty_path();
            let field0 = self.arena.extend_path(empty, ProjElem::Field(0));
            let payload = self.walk().fresh();
            self.constraints.add(Constraint::Copy {
                dst: payload,
                src: arg0,
            });
            let arg0_f0 = self.arena.project(arg0, field0);
            if let Some(af0) = arg0_f0 {
                self.constraints.add(Constraint::Copy {
                    dst: payload,
                    src: af0,
                });
            }
            let arg0_ty = crate::util::safe_instantiate_mir_ty(
                self.tcx,
                self.caller,
                self.typing_env,
                args[0].node.ty(self.body, self.tcx),
            );
            let payload_ty = if matches!(method, "map_err" | "or_else" | "unwrap_or_else")
                && let ty::TyKind::Adt(_, adt_args) = *arg0_ty.kind()
            {
                adt_args.types().nth(1)
            } else {
                self.extract_option_or_result_payload_ty(arg0_ty)
            };
            if let Some(pt) = payload_ty {
                if let Some(af0) = arg0_f0 {
                    self.copy_aggregate_slot_prefixes(payload, af0, pt);
                }
                self.copy_aggregate_slot_prefixes(payload, arg0, pt);
            }
            return Some(payload);
        }

        // `RefCell::replace_with(&self, f: impl FnOnce(&mut T) -> T)`:
        // `args[0]` is `&RefCell<T>`, so `Load(args[0])` yields `{ H_refcell }` (`&mut T`).
        if (outer_path.starts_with("core::cell::RefCell")
            || outer_path.starts_with("std::cell::RefCell"))
            && method == "replace_with"
            && cb_arg_idx == 1
        {
            let arg0 = arg_nodes.first().copied().flatten()?;
            let payload = self.walk().fresh();
            self.constraints.add(Constraint::Load {
                dst: payload,
                src: arg0,
            });
            return Some(payload);
        }

        // `AtomicPtr::fetch_update(&self, set, fetch, f: impl FnMut(*mut T) -> Option<*mut T>)`:
        // `args[0]` is `&AtomicPtr<T>`, so `Load(args[0])` yields the stored `*mut T`.
        if (outer_path.starts_with("core::sync::atomic::AtomicPtr")
            || outer_path.starts_with("std::sync::atomic::AtomicPtr")
            || outer_path.starts_with("core::sync::atomic::Atomic::")
            || outer_path.starts_with("std::sync::atomic::Atomic::"))
            && method == "fetch_update"
            && cb_arg_idx == 3
        {
            let arg0 = arg_nodes.first().copied().flatten()?;
            let payload = self.walk().fresh();
            self.constraints.add(Constraint::Load {
                dst: payload,
                src: arg0,
            });
            return Some(payload);
        }

        // `MutexGuard` / `RwLock*Guard` / `Mapped*Guard` / `Ref` / `RefMut`
        // `::{map, try_map, filter_map}(guard, f)`: `Copy + Load` of `args[0]`
        // matches `SyncLockAndDerefModel` and yields `&T`/`&mut T` pointing at `H_lock`.
        let is_guard_or_ref = (outer_path.starts_with("std::")
            || outer_path.starts_with("core::")
            || outer_path.starts_with("parking_lot::")
            || outer_path.starts_with("lock_api::")
            || outer_path.starts_with("spin::")
            || outer_path.starts_with("tokio::sync::"))
            && (outer_path.contains("MutexGuard")
                || outer_path.contains("RwLockReadGuard")
                || outer_path.contains("RwLockWriteGuard")
                || outer_path.contains("MappedMutexGuard")
                || outer_path.contains("MappedRwLockReadGuard")
                || outer_path.contains("MappedRwLockWriteGuard")
                || ((outer_path.starts_with("core::cell::Ref")
                    || outer_path.starts_with("std::cell::Ref"))
                    && !outer_path.starts_with("core::cell::RefCell")
                    && !outer_path.starts_with("std::cell::RefCell")));
        if is_guard_or_ref && matches!(method, "map" | "try_map" | "filter_map") && cb_arg_idx == 1
        {
            let arg0 = arg_nodes.first().copied().flatten()?;
            let payload = self.walk().fresh();
            self.constraints.add(Constraint::Copy {
                dst: payload,
                src: arg0,
            });
            self.constraints.add(Constraint::Load {
                dst: payload,
                src: arg0,
            });
            return Some(payload);
        }

        // `std::thread::LocalKey::{with, try_with}(&'static self, f: impl FnOnce(&T) -> R)`:
        // `args[0]` points to `Global(CELL)` (seeded with `T`'s 2-hop container inner
        // globals), so pass `args[0]` directly as `&T` to the callback.
        if (outer_path.starts_with("std::thread::local::LocalKey::")
            || outer_path.starts_with("std::thread::LocalKey::"))
            && matches!(method, "with" | "try_with")
            && cb_arg_idx == 1
        {
            return arg_nodes.first().copied().flatten();
        }

        // `Condvar::{wait_while, wait_timeout_while}(&self, guard, ..., f)`:
        // `args[1]` is the mutex guard; pass `&mut T` (`Copy + Load` of `guard`).
        if (outer_path.starts_with("std::") || outer_path.starts_with("parking_lot::"))
            && outer_path.contains("Condvar")
            && ((method == "wait_while" && cb_arg_idx == 2)
                || (method == "wait_timeout_while" && cb_arg_idx == 3))
        {
            let guard = arg_nodes.get(1).copied().flatten()?;
            let payload = self.walk().fresh();
            self.constraints.add(Constraint::Copy {
                dst: payload,
                src: guard,
            });
            self.constraints.add(Constraint::Load {
                dst: payload,
                src: guard,
            });
            return Some(payload);
        }

        None
    }

    /// Execute a [`CallModel`]'s declarative [`AggregateSpec`] to propagate
    /// composite-type (`struct`/`enum`/`tuple`/array) field prefixes across
    /// container, cell, channel, and join-handle slots.
    #[allow(clippy::too_many_arguments)]
    fn apply_model_aggregate_spec(
        &mut self,
        spec: AggregateSpec,
        nodes: &CallNodes,
        args: &[Spanned<Operand<'tcx>>],
        destination: &Place<'tcx>,
        method: &str,
        closure_arg_ret_ty: Option<ty::Ty<'tcx>>,
        closure_arg_ret_in_f0: bool,
        dest_proj_addr: Option<LocId>,
        f0_path: Option<FieldPath>,
        f0_1_path: Option<FieldPath>,
    ) {
        let resolve_slot = |slot: AggregateSlot| -> Option<LocId> {
            match slot {
                AggregateSlot::Dest => Some(nodes.dest),
                AggregateSlot::Arg0 => nodes.args.first().copied().flatten(),
                AggregateSlot::DerefArg0 => nodes.deref_arg0,
                AggregateSlot::ContainerElem => nodes
                    .container_elem_addr
                    .or_else(|| nodes.args.first().copied().flatten()),
                AggregateSlot::FreshHeapElem => nodes.fresh_heap_elem_addr,
            }
        };

        if let Some((slot, src)) = spec.store
            && let Some(dst_ptr) = resolve_slot(slot)
        {
            match src {
                AggregateStoreSrc::Arg(i) => {
                    if let (Some(Some(val)), Some(arg_sp)) =
                        (nodes.args.get(i).copied(), args.get(i))
                    {
                        let val_ty = arg_sp.node.ty(self.body, self.tcx);
                        self.emit_aggregate_store_to_ptr(dst_ptr, val, val_ty);
                    }
                }
                AggregateStoreSrc::LastArg => {
                    if let Some(last_idx) = args.len().checked_sub(1)
                        && let Some(Some(val)) = nodes.args.get(last_idx).copied()
                    {
                        let val_ty = args[last_idx].node.ty(self.body, self.tcx);
                        self.emit_aggregate_store_to_ptr(dst_ptr, val, val_ty);
                    }
                }
                AggregateStoreSrc::ClosureRet => {
                    if let Some(cb_ty) = closure_arg_ret_ty {
                        if closure_arg_ret_in_f0 {
                            if let Some(clo_f0) = nodes.closure_arg_ret_f0 {
                                self.emit_aggregate_store_to_ptr(dst_ptr, clo_f0, cb_ty);
                            }
                        } else if method == "get_or_try_init" {
                            if let (Some(clo_f0), Some(ok_ty)) = (
                                nodes.closure_arg_ret_f0,
                                self.extract_option_or_result_payload_ty(cb_ty),
                            ) {
                                self.emit_aggregate_store_to_ptr(dst_ptr, clo_f0, ok_ty);
                            }
                        } else if let Some(clo_ret) = nodes.closure_arg_ret {
                            self.emit_aggregate_store_to_ptr(dst_ptr, clo_ret, cb_ty);
                        }
                    }
                }
                AggregateStoreSrc::ClosureRetOrArg(i) => {
                    if let (Some(clo_ret), Some(cb_ty)) = (nodes.closure_arg_ret, closure_arg_ret_ty)
                    {
                        self.emit_aggregate_store_to_ptr(dst_ptr, clo_ret, cb_ty);
                    } else if let (Some(Some(val)), Some(arg_sp)) =
                        (nodes.args.get(i).copied(), args.get(i))
                    {
                        let val_ty = arg_sp.node.ty(self.body, self.tcx);
                        self.emit_aggregate_store_to_ptr(dst_ptr, val, val_ty);
                    }
                }
            }
        }

        if let Some((slot, dst_kind)) = spec.load
            && let Some(src_ptr) = resolve_slot(slot)
        {
            let ret_ty = crate::util::safe_instantiate_mir_ty(
                self.tcx,
                self.caller,
                self.typing_env,
                destination.ty(self.body, self.tcx).ty,
            );
            let empty = self.arena.empty_path();
            match dst_kind {
                AggregateLoadDst::Dest => {
                    // Skip `Pin<P>` pointer wrappers (e.g. `Pin::as_ref` / `Pin::as_mut`),
                    // whose inner field is a pointer rather than a loaded composite payload.
                    let is_pin = matches!(
                        *ret_ty.kind(),
                        ty::TyKind::Adt(adt, _) if {
                            let p = self.cached_def_path(adt.did());
                            p.as_ref() == "core::pin::Pin" || p.as_ref() == "std::pin::Pin"
                        }
                    );
                    if !is_pin {
                        self.emit_aggregate_load_from_ptr(
                            nodes.dest,
                            src_ptr,
                            ret_ty,
                            dest_proj_addr,
                            empty,
                        );
                    }
                }
                AggregateLoadDst::DestField0 => {
                    if let (Some(df0), Some(f0_p), Some(payload_ty)) = (
                        nodes.dest_field0,
                        f0_path,
                        self.extract_option_or_result_payload_ty(ret_ty),
                    ) {
                        self.emit_aggregate_load_from_ptr(
                            df0,
                            src_ptr,
                            payload_ty,
                            dest_proj_addr,
                            f0_p,
                        );
                    }
                }
                AggregateLoadDst::IterNextPayload => {
                    if let Some(item_ty) = self.extract_option_or_result_payload_ty(ret_ty) {
                        let is_map_kv_iter = args.first().is_some_and(|a| {
                            let iter_ty = crate::util::safe_instantiate_mir_ty(
                                self.tcx,
                                self.caller,
                                self.typing_env,
                                a.node.ty(self.body, self.tcx),
                            )
                            .peel_refs();
                            if let ty::TyKind::Adt(adt, _) = *iter_ty.kind() {
                                let p = self.cached_def_path(adt.did());
                                (p.contains("hash::map::")
                                    || p.contains("hashbrown::map::")
                                    || p.contains("btree::map::"))
                                    && (p.ends_with("::Iter")
                                        || p.ends_with("::IterMut")
                                        || p.ends_with("::IntoIter"))
                            } else {
                                false
                            }
                        });
                        if is_map_kv_iter {
                            if let ty::TyKind::Tuple(elems) = *item_ty.kind()
                                && elems.len() == 2
                                && let (Some(df0_1), Some(f0_1_p)) =
                                    (nodes.dest_field0_1, f0_1_path)
                            {
                                self.emit_aggregate_load_from_ptr(
                                    df0_1,
                                    src_ptr,
                                    elems[1],
                                    dest_proj_addr,
                                    f0_1_p,
                                );
                            }
                        } else if let (Some(df0), Some(f0_p)) = (nodes.dest_field0, f0_path) {
                            self.emit_aggregate_load_from_ptr(
                                df0,
                                src_ptr,
                                item_ty,
                                dest_proj_addr,
                                f0_p,
                            );
                        }
                    }
                }
            }
        }

        if spec.swap_cells
            && let (Some(heap_a), Some([heap_b, _, _]), Some(arg0_sp)) =
                (nodes.deref_arg0, nodes.swap_temps, args.first())
        {
            let cell_ty = crate::util::safe_instantiate_mir_ty(
                self.tcx,
                self.caller,
                self.typing_env,
                arg0_sp.node.ty(self.body, self.tcx),
            )
            .peel_refs();
            if let ty::TyKind::Adt(_, adt_args) = *cell_ty.kind()
                && let Some(inner_ty) = adt_args.types().next()
            {
                self.emit_aggregate_swap_ptrs(heap_a, heap_b, inner_ty);
            }
        }
    }
}

/// Extract `(concrete_ty, dyn_ty, dst_field_offset)` from an `Unsize` coercion
/// that turns a pointer/smart-pointer/custom-DST to a concrete type into a
/// trait object (`dyn Trait`).
///
/// Recursively peels matching `Ref`, `RawPtr`, transparent stdlib smart-pointer
/// / sync wrappers (`Box`, `Arc`, `Rc`, `Pin`, `NonNull`, `Unique`, `Mutex`,
/// `RwLock`, `RefCell`, `Cell`, `UnsafeCell`, `ManuallyDrop`), and custom DST
/// structs (recording each unsized struct tail's `ProjElem::Field(i)` offset so
/// `w.inner.method()` resolves cleanly) until the target reaches `TyKind::Dynamic(..)`.
fn extract_unsize_concrete_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    src: ty::Ty<'tcx>,
    dst: ty::Ty<'tcx>,
) -> Option<(ty::Ty<'tcx>, ty::Ty<'tcx>, SmallVec<[ProjElem; 4]>)> {
    let mut offset = SmallVec::new();
    let (concrete_ty, dyn_ty) =
        extract_unsize_concrete_ty_inner(tcx, typing_env, src, dst, 0, &mut offset)?;
    Some((concrete_ty, dyn_ty, offset))
}

fn is_unsize_transparent_wrapper_adt(tcx: TyCtxt<'_>, did: DefId) -> bool {
    let p = tcx.def_path_str(did);
    let is_std_or_sync = p.starts_with("std::")
        || p.starts_with("core::")
        || p.starts_with("alloc::")
        || p.starts_with("parking_lot::")
        || p.starts_with("tokio::sync::")
        || p.starts_with("spin::");
    if !is_std_or_sync {
        return false;
    }
    let name = p.rsplit("::").next().unwrap_or("");
    matches!(
        name,
        "Box"
            | "Arc"
            | "Rc"
            | "Weak"
            | "Pin"
            | "PinMacroHelper"
            | "NonNull"
            | "Unique"
            | "ManuallyDrop"
            | "UnsafeCell"
            | "Cell"
            | "RefCell"
            | "Mutex"
            | "RwLock"
    )
}

fn extract_unsize_concrete_ty_inner<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    src: ty::Ty<'tcx>,
    dst: ty::Ty<'tcx>,
    depth: usize,
    offset: &mut SmallVec<[ProjElem; 4]>,
) -> Option<(ty::Ty<'tcx>, ty::Ty<'tcx>)> {
    if depth >= 8 {
        return None;
    }
    match (src.kind(), dst.kind()) {
        (ty::TyKind::Ref(_, s, _), ty::TyKind::Ref(_, d, _))
        | (ty::TyKind::RawPtr(s, _), ty::TyKind::RawPtr(d, _)) => {
            extract_unsize_concrete_ty_inner(tcx, typing_env, *s, *d, depth + 1, offset)
        }
        (ty::TyKind::Adt(sd, sargs), ty::TyKind::Adt(dd, dargs)) if sd.did() == dd.did() => {
            if is_unsize_transparent_wrapper_adt(tcx, sd.did()) || !sd.is_struct() {
                for (sa, da) in sargs.iter().zip(dargs.iter()) {
                    if let (Some(st), Some(dt)) = (sa.as_type(), da.as_type())
                        && st != dt
                        && let Some(found) = extract_unsize_concrete_ty_inner(
                            tcx,
                            typing_env,
                            st,
                            dt,
                            depth + 1,
                            offset,
                        )
                    {
                        return Some(found);
                    }
                }
                return None;
            }
            // Custom DST struct (`struct Wrapper<T: ?Sized> { ..., inner: T }`):
            // find the concrete field whose type changed under unsizing and record
            // its `ProjElem::Field(i)` offset.
            let variant = sd.non_enum_variant();
            for (i, field) in variant.fields.iter().enumerate() {
                let st = crate::util::safe_normalize_ty(tcx, typing_env, field.ty(tcx, *sargs));
                let dt = crate::util::safe_normalize_ty(tcx, typing_env, field.ty(tcx, *dargs));
                if st != dt {
                    let saved_len = offset.len();
                    offset.push(ProjElem::Field(i as u32));
                    if let Some(found) = extract_unsize_concrete_ty_inner(
                        tcx,
                        typing_env,
                        st,
                        dt,
                        depth + 1,
                        offset,
                    ) {
                        return Some(found);
                    }
                    offset.truncate(saved_len);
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

    #[test]
    fn ssa_cfg_plan_separates_reassignment_and_merges_branches_loops_and_unwinds() {
        // CFG:
        // bb0: r = def0 (stmt 0), call -> normal: bb1, unwind: bb4 (defines r via term_def!)
        // bb1: branch -> bb2, bb3
        // bb2: r = def2 (stmt 0) -> bb3
        // bb3: loop header / join (preds: bb1, bb2, bb3 itself!) -> stmt 0 defines r = def3; loops to bb3
        // bb4: cleanup block from bb0 call unwind (must see def0, NOT bb0's term_def!)
        //      and ends with a DIVERGING call (`normal: None`, unwind -> bb5) that defines `r`:
        // bb5: unwind from diverging call in bb4 (must STILL see def0, NOT bb4's unexecuted term_def!)
        let mut next_temp = 1_000_000u32;
        let r_local = 5u32;
        let input = SsaCfgInput {
            num_bbs: 6,
            succs: vec![
                vec![1, 4], // bb0 -> bb1 (normal), bb4 (unwind)
                vec![2, 3], // bb1 -> bb2, bb3
                vec![3],    // bb2 -> bb3
                vec![3],    // bb3 -> bb3 (self-loop back-edge!)
                vec![5],    // bb4 -> bb5 (diverging call unwind!)
                vec![],     // bb5
            ],
            term_kind: vec![
                SsaTermKind::Call { normal: Some(1) },
                SsaTermKind::NonCall,
                SsaTermKind::NonCall,
                SsaTermKind::NonCall,
                SsaTermKind::Call { normal: None },
                SsaTermKind::NonCall,
            ],
            eligible_locals: vec![r_local],
            stmt_defs: vec![
                vec![(0, r_local)], // bb0 stmt 0
                vec![],
                vec![(0, r_local)], // bb2 stmt 0
                vec![(0, r_local)], // bb3 stmt 0
                vec![],
                vec![],
            ],
            term_defs: vec![Some(r_local), None, None, None, Some(r_local), None],
        };

        let plan = compute_ssa_cfg_plan(&input, &mut next_temp);
        let v_bb0_stmt = plan.stmt_def_ver[&(r_local, 0, 0)];
        let v_bb0_call = plan.term_def_ver[&(r_local, 0)];
        let v_bb4_div_call = plan.term_def_ver[&(r_local, 4)];
        let v_bb2_stmt = plan.stmt_def_ver[&(r_local, 2, 0)];
        let v_bb3_stmt = plan.stmt_def_ver[&(r_local, 3, 0)];

        // bb1 (normal call successor) sees post-call version; bb4 (unwind) AND
        // bb5 (unwind of diverging call in bb4) BOTH see pre-call `v_bb0_stmt`!
        assert_eq!(plan.bb_entry_ver[&(r_local, 1)], v_bb0_call);
        assert_eq!(plan.bb_entry_ver[&(r_local, 4)], v_bb0_stmt);
        assert_eq!(plan.bb_entry_ver[&(r_local, 5)], v_bb0_stmt);
        assert_ne!(v_bb4_div_call, v_bb0_stmt);
        assert_ne!(v_bb0_call, v_bb0_stmt);

        // bb3 (multi-pred join + loop header) receives a phi merged from bb1, bb2, AND bb3!
        let phi_bb3 = plan.bb_entry_ver[&(r_local, 3)];
        assert!(plan.phi_copies.contains(&(phi_bb3, v_bb0_call)));
        assert!(plan.phi_copies.contains(&(phi_bb3, v_bb2_stmt)));
        assert!(plan.phi_copies.contains(&(phi_bb3, v_bb3_stmt)));

        // Solve constraints to confirm strong update between bb0_stmt and bb0_call,
        // while bb3 phi and orig_local receive the sound union.
        let mut arena = LocArena::default();
        let mut cs = ConstraintSet::default();
        let empty = arena.empty_path();
        let h0 = arena.heap(AllocSite { func: 0, bb: 0, idx: 0 }, empty);
        let h1 = arena.heap(AllocSite { func: 0, bb: 0, idx: 1 }, empty);
        let h2 = arena.heap(AllocSite { func: 0, bb: 2, idx: 0 }, empty);
        let h3 = arena.heap(AllocSite { func: 0, bb: 3, idx: 0 }, empty);

        let slot = |a: &mut LocArena, base: u32| a.var(0, base, empty);
        for &(dst_b, src_b) in &plan.phi_copies {
            let (d, s) = (slot(&mut arena, dst_b), slot(&mut arena, src_b));
            cs.add(Constraint::Copy { dst: d, src: s });
        }
        for &(orig_b, ver_b) in &plan.orig_sink_copies {
            let (d, s) = (slot(&mut arena, orig_b), slot(&mut arena, ver_b));
            cs.add(Constraint::Copy { dst: d, src: s });
        }
        let s0 = slot(&mut arena, v_bb0_stmt);
        let s1 = slot(&mut arena, v_bb0_call);
        let s2 = slot(&mut arena, v_bb2_stmt);
        let s3 = slot(&mut arena, v_bb3_stmt);
        let sphi = slot(&mut arena, phi_bb3);
        let sorig = slot(&mut arena, r_local);
        cs.add(Constraint::AddressOf { dst: s0, obj: h0 });
        cs.add(Constraint::AddressOf { dst: s1, obj: h1 });
        cs.add(Constraint::AddressOf { dst: s2, obj: h2 });
        cs.add(Constraint::AddressOf { dst: s3, obj: h3 });

        let pts = Solver::new(arena.loc_count()).solve(&cs, &mut arena);
        // Strong update: s0 and s1 stay strictly disjoint!
        assert!(pts.points_to(s0).contains(h0));
        assert!(!pts.points_to(s0).contains(h1));
        assert!(pts.points_to(s1).contains(h1));
        assert!(!pts.points_to(s1).contains(h0));
        // Join/loop phi soundly merges h1, h2, h3 (and NOT overwritten h0).
        assert!(!pts.points_to(sphi).contains(h0));
        assert!(pts.points_to(sphi).contains(h1));
        assert!(pts.points_to(sphi).contains(h2));
        assert!(pts.points_to(sphi).contains(h3));
        // Original local sink soundly holds union of all versions {h0, h1, h2, h3}.
        for h in [h0, h1, h2, h3] {
            assert!(pts.points_to(sorig).contains(h));
        }
    }

    #[test]
    fn aggregate_store_load_and_swap_propagate_nested_fields_through_pointer_slots() {
        let mut arena = LocArena::default();
        let mut cs = ConstraintSet::default();
        let empty = arena.empty_path();
        let ctx_id = arena.empty_context_id();
        let f0 = arena.extend_path(empty, ProjElem::Field(0));
        let f1 = arena.extend_path(empty, ProjElem::Field(1));
        let mut next_temp = 1_000_000u32;

        // Container slot A (`ptr_a -> slot_a`) and slot B (`ptr_b -> slot_b`).
        let slot_a = arena.heap(AllocSite { func: 0, bb: 0, idx: 1 }, empty);
        let slot_b = arena.heap(AllocSite { func: 0, bb: 0, idx: 2 }, empty);
        let ptr_a = arena.var(0, 1, empty);
        let ptr_b = arena.var(0, 2, empty);
        cs.add(Constraint::AddressOf { dst: ptr_a, obj: slot_a });
        cs.add(Constraint::AddressOf { dst: ptr_b, obj: slot_b });

        // Composite value `pair` with fields `.0 -> lock0`, `.1 -> lock1`.
        let lock0 = arena.heap(AllocSite { func: 0, bb: 1, idx: 1 }, empty);
        let lock1 = arena.heap(AllocSite { func: 0, bb: 1, idx: 2 }, empty);
        let pair_val = arena.var(0, 3, empty);
        let pair_f0 = arena.var(0, 3, f0);
        let pair_f1 = arena.var(0, 3, f1);
        cs.add(Constraint::AddressOf { dst: pair_f0, obj: lock0 });
        cs.add(Constraint::AddressOf { dst: pair_f1, obj: lock1 });

        // 1. Store composite `pair_val` into `*ptr_a`.
        emit_aggregate_store_to_ptr_paths(
            &mut arena,
            &mut cs,
            &mut next_temp,
            0,
            ctx_id,
            ptr_a,
            pair_val,
            &[f0, f1],
        );
        // 2. Swap composite slots `*ptr_a <-> *ptr_b`.
        emit_aggregate_swap_ptrs_paths(
            &mut arena,
            &mut cs,
            &mut next_temp,
            0,
            ctx_id,
            ptr_a,
            ptr_b,
            &[f0, f1],
        );
        // 3. Load composite value from `*ptr_b` into `out_opt.0` (`Option<Pair>`).
        let out_opt = arena.var(0, 4, empty);
        let out_opt_f0 = arena.project(out_opt, f0).unwrap();
        emit_aggregate_load_from_ptr_paths(
            &mut arena,
            &mut cs,
            &mut next_temp,
            0,
            ctx_id,
            out_opt_f0,
            ptr_b,
            &[f0, f1],
            None,
            f0,
        );

        let pts = Solver::new(arena.loc_count()).solve(&cs, &mut arena);
        let out_f0_f0 = arena.project(out_opt_f0, f0).unwrap();
        let out_f0_f1 = arena.project(out_opt_f0, f1).unwrap();
        assert!(pts.points_to(out_f0_f0).contains(lock0));
        assert!(!pts.points_to(out_f0_f0).contains(lock1));
        assert!(pts.points_to(out_f0_f1).contains(lock1));
        assert!(!pts.points_to(out_f0_f1).contains(lock0));
    }

    #[test]
    fn by_value_array_into_iter_yields_all_const_index_elements() {
        use crate::memory::pta::model::std_sync::{ContainerIterCreateModel, StdIteratorNextModel};
        use crate::memory::pta::model::{CallModel, CallNodes};
        use smallvec::smallvec;

        let mut arena = LocArena::default();
        let mut cs = ConstraintSet::default();
        let empty = arena.empty_path();
        let ci0 = arena.extend_path(empty, ProjElem::ConstIndex(0));
        let ci1 = arena.extend_path(empty, ProjElem::ConstIndex(1));
        let idx = arena.extend_path(empty, ProjElem::Index);
        let f0 = arena.extend_path(empty, ProjElem::Field(0));

        let arr = arena.var(0, 1, empty);
        let arr_0 = arena.var(0, 1, ci0);
        let arr_1 = arena.var(0, 1, ci1);
        let arc0 = arena.heap(AllocSite { func: 0, bb: 0, idx: 1 }, empty);
        let arc1 = arena.heap(AllocSite { func: 0, bb: 0, idx: 2 }, empty);
        cs.add(Constraint::AddressOf { dst: arr_0, obj: arc0 });
        cs.add(Constraint::AddressOf { dst: arr_1, obj: arc1 });

        // By-value array `container_elem_addr`: `AddressOf(arr_addr, V_arr)` + `Offset([Index])`.
        let arr_addr = arena.var(0, 2, empty);
        let elem_addr = arena.var(0, 3, empty);
        cs.add(Constraint::AddressOf { dst: arr_addr, obj: arr });
        cs.add(Constraint::Offset { dst: elem_addr, src: arr_addr, suffix: idx });

        let iter = arena.var(0, 4, empty);
        let iter_ref = arena.var(0, 5, empty);
        let deref_iter = arena.var(0, 6, empty);
        let item = arena.var(0, 7, empty);
        let item_f0 = arena.var(0, 7, f0);
        ContainerIterCreateModel.emit(
            &CallNodes {
                dest: iter,
                dest_field0: None,
                dest_field1: None,
                dest_field0_1: None,
                container_elem_addr: Some(elem_addr),
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![Some(arr)],
                mut_ref_args: smallvec![false],
                fresh_heap: 99,
                fresh_ptr: None,
            },
            &mut cs,
        );
        cs.add(Constraint::AddressOf { dst: iter_ref, obj: iter });
        cs.add(Constraint::Load { dst: deref_iter, src: iter_ref });
        StdIteratorNextModel.emit(
            &CallNodes {
                dest: item,
                dest_field0: Some(item_f0),
                dest_field1: None,
                dest_field0_1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: Some(deref_iter),
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![Some(iter_ref)],
                mut_ref_args: smallvec![true],
                fresh_heap: 98,
                fresh_ptr: None,
            },
            &mut cs,
        );

        let pts = Solver::new(arena.loc_count()).solve(&cs, &mut arena);
        assert!(pts.points_to(item_f0).contains(arc0));
        assert!(pts.points_to(item_f0).contains(arc1));
    }

    #[test]
    fn mem_ptr_replace_swap_and_two_hop_container_path_matchers() {
        assert!(is_mem_or_ptr_replace_path("core::mem::replace", "replace"));
        assert!(is_mem_or_ptr_replace_path("core::ptr::replace", "replace"));
        assert!(is_mem_or_ptr_replace_path(
            "core::ptr::mut_ptr::<impl *mut T>::replace",
            "replace"
        ));
        assert!(is_mem_or_ptr_replace_path(
            "core::ptr::non_null::NonNull::replace",
            "replace"
        ));
        assert!(!is_mem_or_ptr_replace_path("my_crate::Foo::replace", "replace"));

        assert!(is_mem_or_ptr_swap_path("core::mem::swap", "swap"));
        assert!(is_mem_or_ptr_swap_path("core::ptr::swap_nonoverlapping", "swap_nonoverlapping"));
        assert!(is_mem_or_ptr_swap_path(
            "core::ptr::mut_ptr::<impl *mut T>::swap",
            "swap"
        ));
        assert!(is_mem_or_ptr_swap_path(
            "core::ptr::non_null::NonNull::swap",
            "swap"
        ));
        assert!(!is_mem_or_ptr_swap_path("core::cell::Cell::swap", "swap"));

        // 2-hop static/const containers vs 1-hop / value-only primitives:
        assert!(is_two_hop_container_adt_path("std::sync::once_lock::OnceLock"));
        assert!(is_two_hop_container_adt_path("core::cell::OnceCell"));
        assert!(is_two_hop_container_adt_path("core::cell::RefCell"));
        assert!(is_two_hop_container_adt_path("core::cell::Cell"));
        assert!(is_two_hop_container_adt_path("core::cell::UnsafeCell"));
        assert!(is_two_hop_container_adt_path("std::sync::poison::mutex::Mutex"));
        assert!(is_two_hop_container_adt_path("std::sync::LazyLock"));
        assert!(!is_two_hop_container_adt_path("core::sync::atomic::AtomicPtr"));
        assert!(!is_two_hop_container_adt_path("tokio::sync::Semaphore"));
        assert!(!is_two_hop_container_adt_path("alloc::sync::Arc"));
        assert!(!is_two_hop_container_adt_path("my_crate::Cell"));
    }
}
