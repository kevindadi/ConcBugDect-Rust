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
const FLATTEN_DEPTH: usize = 6;

/// Upper bound on flattened leaf paths emitted for a single type to prevent
/// combinatorial blowup on large structs/enums.
const MAX_LEAF_PATHS: usize = 64;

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
fn is_pure_scalar_ty(ty: Ty<'_>) -> bool {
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
        "Mutex"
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
    if out.len() >= MAX_LEAF_PATHS {
        return;
    }
    if depth > 0 && is_pure_scalar_ty(ty) {
        return;
    }
    if depth >= FLATTEN_DEPTH {
        out.push(path);
        return;
    }
    match ty.kind() {
        TyKind::Tuple(elems) => {
            for (i, e) in elems.iter().enumerate() {
                if out.len() >= MAX_LEAF_PATHS {
                    break;
                }
                let p = arena.extend_path(path, ProjElem::Field(i as u32));
                flatten(tcx, env, e, p, depth + 1, arena, expansion_policy, out);
            }
        }
        TyKind::Adt(def, args) if def.is_struct() => {
            if is_opaque_stdlib_leaf_adt(tcx, *def, expansion_policy) {
                out.push(path);
                return;
            }
            let variant = def.non_enum_variant();
            for (i, f) in variant.fields.iter().enumerate() {
                if out.len() >= MAX_LEAF_PATHS {
                    break;
                }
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
                if out.len() >= MAX_LEAF_PATHS {
                    break;
                }
                for (i, f) in variant.fields.iter().enumerate() {
                    if out.len() >= MAX_LEAF_PATHS {
                        break;
                    }
                    has_fields = true;
                    let fty = crate::util::safe_normalize_ty(tcx, env, f.ty(tcx, *args));
                    let p = arena.extend_path(path, ProjElem::Field(i as u32));
                    flatten(tcx, env, fty, p, depth + 1, arena, expansion_policy, out);
                }
            }
            if !has_fields && out.len() < MAX_LEAF_PATHS {
                out.push(path);
            }
        }
        TyKind::Closure(_, args) => {
            // Always preserve the closure slot itself so `AddressOf { dst, obj: clo_heap }`
            // (used for indirect-call target resolution) survives even when upvars are empty
            // or pure-scalar.
            out.push(path);
            for (i, uty) in args.as_closure().upvar_tys().iter().enumerate() {
                if out.len() >= MAX_LEAF_PATHS {
                    break;
                }
                let p = arena.extend_path(path, ProjElem::Field(i as u32));
                flatten(tcx, env, uty, p, depth + 1, arena, expansion_policy, out);
            }
        }
        TyKind::Array(elem, _) | TyKind::Slice(elem) => {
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
