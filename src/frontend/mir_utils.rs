//! Low-level MIR inspection utilities shared across the frontend (`mir_to_cir`,
//! `blocking`, and `shared_mem`).
//!
//! # Responsibilities
//! - Classifies atomic operation names ([`atomic_api_from_name`]) and extracts
//!   read `Place`s from MIR `Operand`s and `Rvalue`s.
//! - Lowers MIR `Place` projection chains into compiler-independent [`AliasPath`]s
//!   ([`place_to_alias_path`] / [`place_to_post_deref_alias_path`]) using PTA's exact
//!   `const_indexable_array_len` and transparent-wrapper skipping rules so frontend
//!   `AliasKey` queries agree 100% with `src/memory/pta/`.
//!
//! # Key Invariants
//! - Transparent wrapper fields (`Box<T>.0`, `ManuallyDrop<T>`, `PinMacroHelper<T>`,
//!   union fields) are elided *without* setting `seen_non_deref = true` so a following
//!   `ProjectionElem::Deref` (such as rustc's `BoxDerefTransmute` `[Field(0), Deref]`)
//!   is still treated as the absorbed leading deref rather than injecting a spurious
//!   leading `AliasProj::Deref`.

use rustc_data_structures::fx::FxHashMap;
use rustc_middle::mir::{Body, Local, Operand, Place, ProjectionElem, Rvalue};
use rustc_middle::ty::{Instance, TyCtxt, TypingEnv};

use pn_backend::ir::{AliasPath, AliasProj};

use crate::frontend::coroutine_layout::resolve_coroutine_saved_field;
use crate::frontend::crate_scope::CrateExpansionPolicy;
use crate::memory::pta::typeutil::{const_indexable_array_len, is_transparent_wrapper_adt_path};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AtomicApi {
    Read,
    Write,
    ReadWrite,
}

pub fn atomic_api_from_name(fn_name: &str) -> Option<AtomicApi> {
    let last_segment = fn_name.rsplit("::").next().unwrap_or(fn_name);
    match last_segment {
        "load" => Some(AtomicApi::Read),
        "store" => Some(AtomicApi::Write),
        "compare_exchange"
        | "compare_exchange_weak"
        | "fetch_add"
        | "fetch_sub"
        | "fetch_and"
        | "fetch_or"
        | "fetch_xor"
        | "fetch_max"
        | "fetch_min"
        | "fetch_nand"
        | "fetch_update"
        | "swap" => Some(AtomicApi::ReadWrite),
        _ => None,
    }
}

pub fn operand_place<'a, 'tcx>(operand: &'a Operand<'tcx>) -> Option<&'a Place<'tcx>> {
    match operand {
        Operand::Move(place) | Operand::Copy(place) => Some(place),
        _ => None,
    }
}

pub fn rvalue_read_places<'a, 'tcx>(rvalue: &'a Rvalue<'tcx>) -> Vec<&'a Place<'tcx>> {
    match rvalue {
        Rvalue::Use(operand, _)
        | Rvalue::Repeat(operand, _)
        | Rvalue::Cast(_, operand, _)
        | Rvalue::UnaryOp(_, operand) => operand_place(operand).into_iter().collect(),
        Rvalue::BinaryOp(_, pair) => {
            let (left, right) = &**pair;
            [operand_place(left), operand_place(right)]
                .into_iter()
                .flatten()
                .collect()
        }
        Rvalue::Ref(_, _, place)
        | Rvalue::RawPtr(_, place)
        | Rvalue::Discriminant(place)
        | Rvalue::CopyForDeref(place) => vec![place],
        Rvalue::Aggregate(_, operands) => operands.iter().filter_map(operand_place).collect(),
        _ => Vec::new(),
    }
}

/// Convert a MIR `Place` projection list (in forward order) into a compiler-independent
/// [`AliasPath`], using PTA's exact `const_indexable_array_len` predicate so frontend
/// `ConstIndex`/`Index` decisions agree 100% with `PlaceWalk` and `flatten`.
///
/// The initial leading `Deref` of a pointer/reference receiver is absorbed by
/// `collapsed_receiver_objects`'s `base_pointees`, while any inner or repeated
/// `Deref` (e.g. `(**pp).field`, `(*((*self).0)).field`) is preserved explicitly
/// as `AliasProj::Deref`.
#[allow(clippy::too_many_arguments)]
pub fn place_to_alias_path<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    instance: Instance<'tcx>,
    typing_env: TypingEnv<'tcx>,
    place: &Place<'tcx>,
    const_usize_locals: &FxHashMap<Local, u32>,
    expansion_policy: &CrateExpansionPolicy,
) -> AliasPath {
    place_projections_to_alias_path(
        tcx,
        body,
        instance,
        typing_env,
        place,
        const_usize_locals,
        expansion_policy,
        false,
    )
}

/// Like [`place_to_alias_path`], but retains ONLY projections appearing after
/// the first `ProjectionElem::Deref` (used for raw-pointer dereference events
/// like `(*ptr).a.b`, `**pp`, and `(**pp).a`). Any subsequent `Deref` beyond
/// the first is preserved explicitly as `AliasProj::Deref`.
#[allow(clippy::too_many_arguments)]
pub fn place_to_post_deref_alias_path<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    instance: Instance<'tcx>,
    typing_env: TypingEnv<'tcx>,
    place: &Place<'tcx>,
    const_usize_locals: &FxHashMap<Local, u32>,
    expansion_policy: &CrateExpansionPolicy,
) -> AliasPath {
    place_projections_to_alias_path(
        tcx,
        body,
        instance,
        typing_env,
        place,
        const_usize_locals,
        expansion_policy,
        true,
    )
}

#[allow(clippy::too_many_arguments)]
fn place_projections_to_alias_path<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    instance: Instance<'tcx>,
    typing_env: TypingEnv<'tcx>,
    place: &Place<'tcx>,
    const_usize_locals: &FxHashMap<Local, u32>,
    expansion_policy: &CrateExpansionPolicy,
    after_first_deref: bool,
) -> AliasPath {
    let mut path = AliasPath::EMPTY;
    let mut seen_first_deref = !after_first_deref;
    let mut seen_non_deref = false;
    let mut leading_derefs = 0usize;

    for (base, elem) in place.iter_projections() {
        if !seen_first_deref {
            if matches!(elem, ProjectionElem::Deref) {
                seen_first_deref = true;
            }
            continue;
        }
        match elem {
            ProjectionElem::Field(f, _) => {
                let base_place_ty = base.ty(body, tcx);
                let base_ty = crate::util::safe_instantiate_mir_ty(
                    tcx,
                    instance,
                    typing_env,
                    base_place_ty.ty,
                );
                if let Some(v_idx) = base_place_ty.variant_index
                    && let rustc_middle::ty::TyKind::Coroutine(cid, coro_args) = *base_ty.kind()
                {
                    seen_non_deref = true;
                    if let Some(encoded) =
                        resolve_coroutine_saved_field(tcx, cid, coro_args, v_idx, f)
                    {
                        path.push(AliasProj::Field(encoded));
                    } else {
                        path.push(AliasProj::Index);
                        path.push(AliasProj::Field(f.as_u32()));
                    }
                    continue;
                }
                // Union fields share overlapping storage at the union's base slot,
                // `ManuallyDrop<T>` / `PinMacroHelper<T>` are transparent wrappers,
                // and `Box<T>.0` (`BoxRaw<T>`, emitted by rustc's `BoxDerefTransmute`
                // lowering) aliases `Box<T>` itself (matching PTA's `place_proj_kinds`).
                let skip_field = base_ty.ty_adt_def().is_some_and(|d| {
                    if d.is_union() {
                        return true;
                    }
                    let p = tcx.def_path_str(d.did());
                    is_transparent_wrapper_adt_path(&p)
                        || (f.as_u32() == 0
                            && (p == "alloc::boxed::Box" || p == "std::boxed::Box"))
                });
                // Only mark `seen_non_deref` when a real field step was emitted;
                // transparent wrapper fields (e.g. `Box.0` before `Deref`) must not
                // force the immediately following leading `Deref` into `AliasProj::Deref`.
                if !skip_field {
                    seen_non_deref = true;
                    path.push(AliasProj::Field(f.as_u32()));
                }
            }
            ProjectionElem::Index(idx_local) => {
                seen_non_deref = true;
                let base_ty = crate::util::safe_instantiate_mir_ty(
                    tcx,
                    instance,
                    typing_env,
                    base.ty(body, tcx).ty,
                );
                if let Some(arr_len) =
                    const_indexable_array_len(tcx, typing_env, base_ty, expansion_policy)
                    && let Some(&k) = const_usize_locals.get(&idx_local)
                    && k < arr_len
                {
                    path.push(AliasProj::ConstIndex(k));
                } else {
                    path.push(AliasProj::Index);
                }
            }
            ProjectionElem::ConstantIndex {
                offset,
                from_end: false,
                ..
            } => {
                seen_non_deref = true;
                let base_ty = crate::util::safe_instantiate_mir_ty(
                    tcx,
                    instance,
                    typing_env,
                    base.ty(body, tcx).ty,
                );
                if let Some(arr_len) =
                    const_indexable_array_len(tcx, typing_env, base_ty, expansion_policy)
                    && offset < arr_len as u64
                {
                    path.push(AliasProj::ConstIndex(offset as u32));
                } else {
                    path.push(AliasProj::Index);
                }
            }
            ProjectionElem::ConstantIndex { from_end: true, .. } => {
                seen_non_deref = true;
                path.push(AliasProj::Index);
            }
            ProjectionElem::Deref => {
                if after_first_deref || seen_non_deref || leading_derefs >= 1 {
                    path.push(AliasProj::Deref);
                } else {
                    leading_derefs += 1;
                }
            }
            ProjectionElem::PhantomDeref
            | ProjectionElem::Downcast(_, _)
            | ProjectionElem::Subslice { .. }
            | ProjectionElem::OpaqueCast(_)
            | ProjectionElem::UnwrapUnsafeBinder(_) => {}
        }
    }
    path
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn atomic_api_classification_covers_read_write_and_rmw() {
        assert_eq!(
            atomic_api_from_name("core::sync::atomic::AtomicBool::load"),
            Some(AtomicApi::Read)
        );
        assert_eq!(
            atomic_api_from_name("core::sync::atomic::AtomicUsize::store"),
            Some(AtomicApi::Write)
        );
        assert_eq!(
            atomic_api_from_name("core::sync::atomic::AtomicUsize::fetch_update"),
            Some(AtomicApi::ReadWrite)
        );
        assert_eq!(
            atomic_api_from_name("core::sync::atomic::AtomicUsize::compare_exchange"),
            Some(AtomicApi::ReadWrite)
        );
        assert_eq!(
            atomic_api_from_name("core::sync::atomic::AtomicUsize::new"),
            None
        );
    }
}
