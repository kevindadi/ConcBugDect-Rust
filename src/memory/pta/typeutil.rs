//! Type-driven enumeration of an aggregate's leaf field paths, used to expand
//! by-value struct / tuple / closure copies into field-wise copies so field
//! contents (e.g. closure upvars) flow across assignments and call binds.
//!
//! Non-pointer-width primitive scalars (`bool`, `char`, `f32`/`f64`, small
//! integers, `()`, `PhantomData`) cannot hold pointer provenance or
//! synchronization identities and are pruned when nested inside aggregates
//! (`usize`/`isize`/`u64`/`i64`/`u128`/`i128` are preserved for `ptr as usize`
//! raw-pointer provenance). Opaque unexpanded standard-library/sync ADTs whose
//! operations are modeled via `CallModel`s terminate flattening at the ADT
//! boundary so internal stdlib layout fields do not bloat `LocArena` or
//! `ConstraintSet`.

extern crate rustc_middle;

use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_middle::ty::{
    AdtDef, IntTy, Ty, TyCtxt, TyKind, TypeVisitableExt, TypingEnv, UintTy,
};
use smallvec::SmallVec;

use super::loc::{FieldPath, LocArena, ProjElem};
use crate::frontend::crate_scope::CrateExpansionPolicy;

/// Maximum nesting depth explored when flattening an aggregate value into leaf
/// field paths. Mirrors the spirit of `FIELD_DEPTH_CAP`.
const FLATTEN_DEPTH: usize = 12;

/// Upper bound on flattened leaf paths expanded before coarsening remaining
/// subtrees to their enclosing prefix path (never silently dropping fields).
const MAX_LEAF_PATHS: usize = 256;

/// Maximum leaf fanout (`N * elem_leaves`) permitted for a fixed-size array
/// `[T; N]` to expand into per-element `ProjElem::ConstIndex(0..N)` slots.
/// Larger or higher-fanout arrays fall back uniformly to `ProjElem::Index`
/// across both `flatten` and `builder.rs` so they always agree 100%.
const CONST_ARRAY_LEAF_BUDGET: usize = 32;

/// Shared predicate deciding whether fixed-size array type `ty` (`[T; N]`)
/// uses element-precise `ProjElem::ConstIndex(0..N)` slots or collapses
/// uniformly to wildcard `ProjElem::Index`.
///
/// Depends strictly on `ty` itself (never on enclosing struct context), so
/// `flatten`, `place_proj_kinds`, `assign_aggregate`, and `Rvalue::Repeat`
/// are guaranteed to agree on every array type.
pub fn const_indexable_array_len<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
    expansion_policy: &CrateExpansionPolicy,
) -> Option<u32> {
    let TyKind::Array(elem, len) = *ty.kind() else {
        return None;
    };
    if len.has_non_region_param() {
        return None;
    }
    let n = len.try_to_target_usize(tcx)?;
    if n == 0 || n > super::loc::CONST_INDEX_CAP as u64 {
        return None;
    }
    let elem_leaves = count_type_leaves(
        tcx,
        typing_env,
        elem,
        0,
        expansion_policy,
        CONST_ARRAY_LEAF_BUDGET + 1,
    );
    if (n as usize).saturating_mul(elem_leaves.max(1)) > CONST_ARRAY_LEAF_BUDGET {
        return None;
    }
    Some(n as u32)
}

fn count_type_leaves<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
    depth: usize,
    expansion_policy: &CrateExpansionPolicy,
    limit: usize,
) -> usize {
    if depth > 0 && is_pure_scalar_ty(ty) {
        return 0;
    }
    if depth >= FLATTEN_DEPTH || limit == 0 {
        return 1;
    }
    match ty.kind() {
        TyKind::Tuple(elems) => {
            let mut total = 0usize;
            for e in elems.iter() {
                total = total.saturating_add(count_type_leaves(
                    tcx,
                    env,
                    e,
                    depth + 1,
                    expansion_policy,
                    limit.saturating_sub(total),
                ));
                if total >= limit {
                    return limit;
                }
            }
            total
        }
        TyKind::Adt(def, args) if def.is_struct() => {
            if is_opaque_stdlib_leaf_adt(tcx, *def, expansion_policy) {
                return 1;
            }
            let mut total = 0usize;
            for f in &def.non_enum_variant().fields {
                let fty = crate::util::safe_normalize_ty(tcx, env, f.ty(tcx, *args));
                total = total.saturating_add(count_type_leaves(
                    tcx,
                    env,
                    fty,
                    depth + 1,
                    expansion_policy,
                    limit.saturating_sub(total),
                ));
                if total >= limit {
                    return limit;
                }
            }
            total
        }
        TyKind::Adt(def, args) if def.is_enum() => {
            if is_opaque_stdlib_leaf_adt(tcx, *def, expansion_policy) {
                return 1;
            }
            let mut total = 0usize;
            let mut has_fields = false;
            for variant in def.variants() {
                for f in &variant.fields {
                    has_fields = true;
                    let fty = crate::util::safe_normalize_ty(tcx, env, f.ty(tcx, *args));
                    total = total.saturating_add(count_type_leaves(
                        tcx,
                        env,
                        fty,
                        depth + 1,
                        expansion_policy,
                        limit.saturating_sub(total),
                    ));
                    if total >= limit {
                        return limit;
                    }
                }
            }
            if has_fields { total } else { 1 }
        }
        TyKind::Adt(def, args) if def.is_union() => {
            if is_opaque_stdlib_leaf_adt(tcx, *def, expansion_policy) {
                return 1;
            }
            let mut total = 1usize;
            for f in &def.non_enum_variant().fields {
                let fty = crate::util::safe_normalize_ty(tcx, env, f.ty(tcx, *args));
                total = total.saturating_add(count_type_leaves(
                    tcx,
                    env,
                    fty,
                    depth + 1,
                    expansion_policy,
                    limit.saturating_sub(total),
                ));
                if total >= limit {
                    return limit;
                }
            }
            total
        }
        TyKind::Closure(_, args) => {
            let mut total = 1usize;
            for uty in args.as_closure().upvar_tys() {
                total = total.saturating_add(count_type_leaves(
                    tcx,
                    env,
                    uty,
                    depth + 1,
                    expansion_policy,
                    limit.saturating_sub(total),
                ));
                if total >= limit {
                    return limit;
                }
            }
            total
        }
        TyKind::Coroutine(_, args) => {
            let mut total = 1usize;
            for uty in args.as_coroutine().upvar_tys() {
                total = total.saturating_add(count_type_leaves(
                    tcx,
                    env,
                    uty,
                    depth + 1,
                    expansion_policy,
                    limit.saturating_sub(total),
                ));
                if total >= limit {
                    return limit;
                }
            }
            total
        }
        TyKind::CoroutineClosure(_, args) => {
            let mut total = 1usize;
            for uty in args.as_coroutine_closure().upvar_tys() {
                total = total.saturating_add(count_type_leaves(
                    tcx,
                    env,
                    uty,
                    depth + 1,
                    expansion_policy,
                    limit.saturating_sub(total),
                ));
                if total >= limit {
                    return limit;
                }
            }
            total
        }
        TyKind::Array(elem, len) => {
            if is_pure_scalar_ty(*elem) {
                return 0;
            }
            let elem_cnt = count_type_leaves(
                tcx,
                env,
                *elem,
                depth + 1,
                expansion_policy,
                limit,
            )
            .max(1);
            if !len.has_non_region_param()
                && let Some(n) = len.try_to_target_usize(tcx)
                && n > 0
                && n <= super::loc::CONST_INDEX_CAP as u64
                && (n as usize).saturating_mul(elem_cnt) <= CONST_ARRAY_LEAF_BUDGET
            {
                ((n as usize) + 1).saturating_mul(elem_cnt).min(limit)
            } else {
                elem_cnt.min(limit)
            }
        }
        TyKind::Slice(elem) => {
            if is_pure_scalar_ty(*elem) {
                0
            } else {
                count_type_leaves(tcx, env, *elem, depth + 1, expansion_policy, limit)
            }
        }
        _ => 1,
    }
}

/// Per-analysis cache mapping region-erased monomorphic types to their flattened leaf paths.
pub type LeafFieldCache<'tcx> = FxHashMap<Ty<'tcx>, SmallVec<[FieldPath; 8]>>;

/// Append to `out` the interned field paths of every immediate-or-nested
/// *aggregate leaf* of `ty`. A "leaf" is a non-aggregate field (pointer,
/// reference, opaque unexpanded sync/collection ADT) or an aggregate reached at
/// `FLATTEN_DEPTH`. Arrays/slices contribute a single `Index` element
/// (index-merged). Enums contribute their fields ignoring the variant tag
/// (sound merge). Closures always emit their own `path` before recursing into
/// captured upvars so closure values (carrying `clo_heap` / `fn_targets`) are
/// never dropped. The empty path is included when `ty` itself is a leaf, so
/// callers can always fall back to a base copy.
pub fn leaf_field_paths<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
    arena: &mut LocArena,
    expansion_policy: &CrateExpansionPolicy,
) -> SmallVec<[FieldPath; 8]> {
    let mut out = SmallVec::new();
    let empty = arena.empty_path();
    flatten(
        tcx,
        typing_env,
        ty,
        empty,
        0,
        arena,
        expansion_policy,
        &mut out,
    );
    if out.is_empty() {
        out.push(empty);
    } else {
        let mut seen = FxHashSet::default();
        out.retain(|p| seen.insert(*p));
    }
    out
}

/// Cached variant of [`leaf_field_paths`] keyed by region-erased monomorphic `Ty`.
/// Polymorphic types (with non-region generic parameters) bypass the cache so
/// normalization remains strictly scoped to the caller's `TypingEnv`.
pub fn leaf_field_paths_cached<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
    arena: &mut LocArena,
    expansion_policy: &CrateExpansionPolicy,
    cache: &mut LeafFieldCache<'tcx>,
) -> SmallVec<[FieldPath; 8]> {
    if ty.has_non_region_param() {
        return leaf_field_paths(tcx, typing_env, ty, arena, expansion_policy);
    }
    let key = tcx.erase_and_anonymize_regions(ty);
    if let Some(cached) = cache.get(&key) {
        return cached.clone();
    }
    let paths = leaf_field_paths(tcx, typing_env, key, arena, expansion_policy);
    cache.insert(key, paths.clone());
    paths
}

/// Returns `true` for non-pointer-width primitive scalar types that cannot
/// carry raw-pointer provenance (`usize`/`isize`/`u64`/`i64`/`u128`/`i128`
/// are deliberately excluded so `struct SendPtr(usize)` keeps its pointer flow)
/// or synchronization identities when nested inside aggregates.
#[inline]
pub(crate) fn is_pure_scalar_ty(ty: Ty<'_>) -> bool {
    match ty.kind() {
        TyKind::Bool
        | TyKind::Char
        | TyKind::Float(_)
        | TyKind::Never
        | TyKind::Str
        | TyKind::Int(IntTy::I8 | IntTy::I16 | IntTy::I32)
        | TyKind::Uint(UintTy::U8 | UintTy::U16 | UintTy::U32) => true,
        TyKind::Tuple(elems) => elems.is_empty(),
        TyKind::Adt(def, _) => def.is_phantom_data(),
        _ => false,
    }
}

/// Returns `true` for unexpanded standard-library / sync-crate opaque container
/// and synchronization ADTs whose operations are modeled via `CallModel`s
/// rather than MIR expansion. Respects `expansion_policy`: if a crate is
/// explicitly expanded into MIR (`--expand-crates` / `-l`), its ADTs are NOT
/// treated as opaque leaves.
/// Returns `true` for `#[repr(transparent)]` single-field stdlib wrapper ADTs
/// whose inner value shares the exact base path (`ManuallyDrop<T>` and
/// `std::pin::PinMacroHelper<T>`). Shared across `typeutil`, `builder`, and `mir_utils`.
#[inline]
pub fn is_transparent_wrapper_adt_path(path: &str) -> bool {
    matches!(
        path,
        "core::mem::manually_drop::ManuallyDrop"
            | "std::mem::ManuallyDrop"
            | "core::mem::ManuallyDrop"
            | "core::pin::PinMacroHelper"
            | "std::pin::PinMacroHelper"
    )
}

#[inline]
fn is_transparent_wrapper_adt(tcx: TyCtxt<'_>, def: AdtDef<'_>) -> bool {
    is_transparent_wrapper_adt_path(&tcx.def_path_str(def.did()))
}

fn is_opaque_stdlib_leaf_adt<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: AdtDef<'tcx>,
    expansion_policy: &CrateExpansionPolicy,
) -> bool {
    if expansion_policy.allows_def_for_cir(tcx, def.did()) {
        return false;
    }
    let path = tcx.def_path_str(def.did());
    let is_std_or_sync = path.starts_with("std::")
        || path.starts_with("core::")
        || path.starts_with("alloc::")
        || path.starts_with("hashbrown::")
        || path.starts_with("parking_lot::")
        || path.starts_with("lock_api::")
        || path.starts_with("spin::")
        || path.starts_with("tokio::sync::")
        || path.starts_with("tokio::task::")
        || path.starts_with("tokio::time::");
    if !is_std_or_sync {
        return false;
    }
    let name = path.rsplit("::").next().unwrap_or("");
    matches!(
        name,
        "Arc"
            | "Rc"
            | "Weak"
            | "Box"
            | "Mutex"
            | "RwLock"
            | "Condvar"
            | "Barrier"
            | "Semaphore"
            | "Notify"
            | "Once"
            | "OnceLock"
            | "LazyLock"
            | "OnceCell"
            | "LazyCell"
            | "AtomicBool"
            | "AtomicI8"
            | "AtomicI16"
            | "AtomicI32"
            | "AtomicI64"
            | "AtomicIsize"
            | "AtomicU8"
            | "AtomicU16"
            | "AtomicU32"
            | "AtomicU64"
            | "AtomicUsize"
            | "AtomicPtr"
            | "Atomic"
            | "Vec"
            | "VecDeque"
            | "HashMap"
            | "HashSet"
            | "BTreeMap"
            | "BTreeSet"
            | "String"
            | "RandomState"
            | "Duration"
            | "Instant"
            | "JoinHandle"
            | "Sender"
            | "SyncSender"
            | "Receiver"
            | "UnboundedSender"
            | "UnboundedReceiver"
    )
}

#[allow(clippy::too_many_arguments)]
fn flatten<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
    path: FieldPath,
    depth: usize,
    arena: &mut LocArena,
    expansion_policy: &CrateExpansionPolicy,
    out: &mut SmallVec<[FieldPath; 8]>,
) {
    if depth > 0 && is_pure_scalar_ty(ty) {
        return;
    }
    if depth >= FLATTEN_DEPTH || out.len() >= MAX_LEAF_PATHS {
        // Soundly coarsen to the enclosing prefix path rather than dropping
        // the subtree when depth or leaf-budget cap is reached.
        out.push(path);
        return;
    }
    match ty.kind() {
        TyKind::Tuple(elems) => {
            for (i, e) in elems.iter().enumerate() {
                let p = arena.extend_path(path, ProjElem::Field(i as u32));
                flatten(tcx, env, e, p, depth + 1, arena, expansion_policy, out);
            }
        }
        TyKind::Adt(def, args) if def.is_struct() => {
            if is_opaque_stdlib_leaf_adt(tcx, *def, expansion_policy) {
                out.push(path);
                return;
            }
            // `ManuallyDrop<T>` and `PinMacroHelper<T>` are `#[repr(transparent)]`;
            // flatten `T` directly at `path` (matching `place_proj_kinds` and
            // `TransparentWrapperCopyModel`).
            if is_transparent_wrapper_adt(tcx, *def) {
                if let Some(f) = def.non_enum_variant().fields.iter().next() {
                    let fty = crate::util::safe_normalize_ty(tcx, env, f.ty(tcx, *args));
                    flatten(tcx, env, fty, path, depth + 1, arena, expansion_policy, out);
                } else {
                    out.push(path);
                }
                return;
            }
            let variant = def.non_enum_variant();
            for (i, f) in variant.fields.iter().enumerate() {
                let fty = crate::util::safe_normalize_ty(tcx, env, f.ty(tcx, *args));
                let p = arena.extend_path(path, ProjElem::Field(i as u32));
                flatten(tcx, env, fty, p, depth + 1, arena, expansion_policy, out);
            }
        }
        TyKind::Adt(def, args) if def.is_enum() => {
            if is_opaque_stdlib_leaf_adt(tcx, *def, expansion_policy) {
                out.push(path);
                return;
            }
            let mut has_fields = false;
            for variant in def.variants() {
                for (i, f) in variant.fields.iter().enumerate() {
                    has_fields = true;
                    let fty = crate::util::safe_normalize_ty(tcx, env, f.ty(tcx, *args));
                    let p = arena.extend_path(path, ProjElem::Field(i as u32));
                    flatten(tcx, env, fty, p, depth + 1, arena, expansion_policy, out);
                }
            }
            if !has_fields {
                out.push(path);
            }
        }
        TyKind::Adt(def, args) if def.is_union() => {
            if is_opaque_stdlib_leaf_adt(tcx, *def, expansion_policy) {
                out.push(path);
                return;
            }
            // Union fields occupy overlapping storage at the union's base path,
            // so emit `path` itself and flatten each variant field directly at `path`
            // without introducing disjoint `ProjElem::Field(i)` segments.
            out.push(path);
            for f in &def.non_enum_variant().fields {
                let fty = crate::util::safe_normalize_ty(tcx, env, f.ty(tcx, *args));
                flatten(tcx, env, fty, path, depth + 1, arena, expansion_policy, out);
            }
        }
        TyKind::Closure(_, args) => {
            // Always preserve the closure slot itself so `AddressOf { dst, obj: clo_heap }`
            // (used for indirect-call target resolution) survives even when upvars are empty
            // or pure-scalar.
            out.push(path);
            for (i, uty) in args.as_closure().upvar_tys().iter().enumerate() {
                let p = arena.extend_path(path, ProjElem::Field(i as u32));
                flatten(tcx, env, uty, p, depth + 1, arena, expansion_policy, out);
            }
        }
        TyKind::Coroutine(_, args) => {
            out.push(path);
            for (i, uty) in args.as_coroutine().upvar_tys().iter().enumerate() {
                let p = arena.extend_path(path, ProjElem::Field(i as u32));
                flatten(tcx, env, uty, p, depth + 1, arena, expansion_policy, out);
            }
        }
        TyKind::CoroutineClosure(_, args) => {
            out.push(path);
            for (i, uty) in args.as_coroutine_closure().upvar_tys().iter().enumerate() {
                let p = arena.extend_path(path, ProjElem::Field(i as u32));
                flatten(tcx, env, uty, p, depth + 1, arena, expansion_policy, out);
            }
        }
        TyKind::Array(elem, _) => {
            if is_pure_scalar_ty(*elem) {
                return;
            }
            if let Some(n) = const_indexable_array_len(tcx, env, ty, expansion_policy) {
                for i in 0..n {
                    let p = arena.extend_path(path, ProjElem::ConstIndex(i));
                    flatten(tcx, env, *elem, p, depth + 1, arena, expansion_policy, out);
                }
            }
            let p = arena.extend_path(path, ProjElem::Index);
            flatten(tcx, env, *elem, p, depth + 1, arena, expansion_policy, out);
        }
        TyKind::Slice(elem) => {
            if is_pure_scalar_ty(*elem) {
                return;
            }
            let p = arena.extend_path(path, ProjElem::Index);
            flatten(tcx, env, *elem, p, depth + 1, arena, expansion_policy, out);
        }
        // Pointers, references, unions, generics, etc. are emitted as leaves.
        _ => out.push(path),
    }
}
