//! Standard-library `Index::index` and `IndexMut::index_mut` call models.
//!
//! # Responsibilities & Invariants
//!
//! - **Outermost `Self`-type gating**: Both [`RangeIndexModel`] and
//!   [`IndexModel`] match *only* when the peeled outermost `Self` type
//!   (`sig.substs[0]`) is a known standard-library indexable container
//!   (`[T]`, `[T; N]`, `str`, `Vec`, `VecDeque`, `HashMap`, `BTreeMap`,
//!   `String`, `OsStr`, `OsString`). User types implementing `Index`/`IndexMut`
//!   are never hijacked and instead dispatch to their resolved MIR bodies
//!   (or `UnknownModel` if unexpanded).
//! - [`RangeIndexModel`] handles range subslicing (`&arr[1..]`, `&vec[..n]`),
//!   preserving container dimensionality via `Copy + Load` (matching MIR
//!   `ProjectionElem::Subslice`) so subsequent element indexing `sub[0]`
//!   resolves to `H_container[*]` rather than double-indexed `H_container[*][*]`.
//! - [`IndexModel`] handles scalar/key element indexing (`&arr[i]`, `&vec[i]`,
//!   `&map[&k]`), reading the container's indexed element address
//!   (`H_container[*]`) and marking the destination as a summary node.

use super::{CallModel, CallNodes, CallSig};
use crate::memory::pta::constraint::{Constraint, ConstraintSet};

#[inline]
fn is_index_trait_path(path: &str) -> bool {
    matches!(
        path,
        "core::ops::index::Index::index"
            | "std::ops::Index::index"
            | "core::ops::index::IndexMut::index_mut"
            | "std::ops::IndexMut::index_mut"
    )
}

#[inline]
fn is_stdlib_indexable_adt_path(path: &str) -> bool {
    matches!(
        path,
        "alloc::vec::Vec"
            | "std::vec::Vec"
            | "alloc::collections::vec_deque::VecDeque"
            | "std::collections::vec_deque::VecDeque"
            | "std::collections::VecDeque"
            | "std::collections::hash::map::HashMap"
            | "std::collections::HashMap"
            | "hashbrown::map::HashMap"
            | "hashbrown::HashMap"
            | "alloc::collections::btree::map::BTreeMap"
            | "std::collections::btree_map::BTreeMap"
            | "std::collections::BTreeMap"
            | "alloc::string::String"
            | "std::string::String"
            | "std::ffi::os_str::OsString"
            | "std::ffi::OsString"
            | "std::ffi::os_str::OsStr"
            | "std::ffi::OsStr"
    )
}

/// Returns `true` strictly when the outermost peeled `Self` type (`substs[0]`)
/// is a standard-library indexable container rather than a user ADT.
fn is_stdlib_indexable_self_ty<'tcx>(sig: &CallSig<'_, 'tcx>) -> bool {
    let Some(self_ty) = sig.first_subst_ty() else {
        return false;
    };
    match self_ty.peel_refs().kind() {
        rustc_middle::ty::TyKind::Slice(_)
        | rustc_middle::ty::TyKind::Array(_, _)
        | rustc_middle::ty::TyKind::Str => true,
        rustc_middle::ty::TyKind::Adt(_, _) => sig
            .first_subst_outer_adt_path()
            .is_some_and(is_stdlib_indexable_adt_path),
        _ => false,
    }
}

fn is_range_index_path(path: &str) -> bool {
    matches!(
        path,
        "core::ops::range::Range"
            | "core::ops::range::RangeFrom"
            | "core::ops::range::RangeTo"
            | "core::ops::range::RangeFull"
            | "core::ops::range::RangeInclusive"
            | "core::ops::range::RangeToInclusive"
            | "std::ops::Range"
            | "std::ops::RangeFrom"
            | "std::ops::RangeTo"
            | "std::ops::RangeFull"
            | "std::ops::RangeInclusive"
            | "std::ops::RangeToInclusive"
    )
}

fn is_range_index_call<'tcx>(sig: &CallSig<'_, 'tcx>) -> bool {
    // `Index<Idx>::index(&self, index: Idx)` / `IndexMut<Idx>::index_mut(&mut self, index: Idx)`
    // carries `[Self, Idx]` in `sig.substs`.
    let Some(idx_ty) = sig.substs.get(1).and_then(|a| a.as_type()) else {
        return false;
    };
    let rustc_middle::ty::TyKind::Adt(adt, _) = idx_ty.peel_refs().kind() else {
        return false;
    };
    is_range_index_path(&sig.tcx.def_path_str(adt.did()))
}

/// Range subslicing (`Index<Range*>` / `IndexMut<Range*>`): returns a subslice
/// referencing the same backing container without adding an `[Index]` level.
pub struct RangeIndexModel;

impl CallModel for RangeIndexModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 2
            && is_index_trait_path(sig.path)
            && is_stdlib_indexable_self_ty(sig)
            && is_range_index_call(sig)
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(Some(container)) = nodes.args.first().copied() {
            // `Copy` handles `&[T]` / `&[T; N]` (where `container` points directly
            // to the array/slice); `Load` handles `&Vec<T>` / `&mut Vec<T>` /
            // `&Arc<Vec<T>>` (where `pts(container) = { V_vec }` and elements live
            // under `pts(V_vec) = { H_vec }` -> `H_vec[*]`), matching `container_elem_addr`.
            out.add(Constraint::Copy {
                dst: nodes.dest,
                src: container,
            });
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: container,
            });
        }
    }
}

/// Element indexing (`Index<usize>` / `IndexMut<usize>` / `HashMap::index`):
/// points into the container's indexed element storage (`H_container[*]`).
pub struct IndexModel;

impl CallModel for IndexModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 2
            && is_index_trait_path(sig.path)
            && is_stdlib_indexable_self_ty(sig)
            && !is_range_index_call(sig)
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(elem_addr) = nodes.container_elem_addr {
            out.add(Constraint::Copy {
                dst: nodes.dest,
                src: elem_addr,
            });
        } else if let Some(Some(container)) = nodes.args.first().copied() {
            out.add(Constraint::Copy {
                dst: nodes.dest,
                src: container,
            });
        }
    }

    fn marks_dest_summary(&self) -> bool {
        true
    }

    fn needs_container_elem_addr(&self) -> bool {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::memory::pta::model::CallNodes;
    use smallvec::smallvec;

    #[test]
    fn index_emits_copy_from_container_elem_addr_or_container() {
        let model = IndexModel;
        let nodes = CallNodes {
            dest: 5,
            dest_field0: None,
            dest_field1: None,
            dest_field0_1: None,
            container_elem_addr: Some(11),
            fresh_heap_elem_addr: None,
            deref_arg0: None,
            swap_temps: None,
            closure_arg_ret: None,
            closure_arg_ret_f0: None,
            args: smallvec![Some(2u32), None],
            mut_ref_args: smallvec![false, false],
            fresh_heap: 9,
            fresh_ptr: None,
        };
        let mut cs = ConstraintSet::default();
        model.emit(&nodes, &mut cs);
        assert_eq!(cs.len(), 1);
        assert!(cs
            .iter()
            .any(|c| *c == Constraint::Copy { dst: 5, src: 11 }));
        assert!(model.needs_container_elem_addr());
        assert!(model.marks_dest_summary());
    }

    #[test]
    fn range_index_preserves_container_without_extra_index_level() {
        let model = RangeIndexModel;
        let nodes = CallNodes {
            dest: 5,
            dest_field0: None,
            dest_field1: None,
            dest_field0_1: None,
            container_elem_addr: Some(11),
            fresh_heap_elem_addr: None,
            deref_arg0: None,
            swap_temps: None,
            closure_arg_ret: None,
            closure_arg_ret_f0: None,
            args: smallvec![Some(2u32), None],
            mut_ref_args: smallvec![false, false],
            fresh_heap: 9,
            fresh_ptr: None,
        };
        let mut cs = ConstraintSet::default();
        model.emit(&nodes, &mut cs);
        assert_eq!(cs.len(), 2);
        assert!(cs
            .iter()
            .any(|c| *c == Constraint::Copy { dst: 5, src: 2 }));
        assert!(cs
            .iter()
            .any(|c| *c == Constraint::Load { dst: 5, src: 2 }));
        assert!(!model.needs_container_elem_addr());
        assert!(!model.marks_dest_summary());
        assert!(is_range_index_path("core::ops::range::RangeFrom"));
        assert!(is_range_index_path("core::ops::range::RangeFull"));
        assert!(!is_range_index_path("core::primitive::usize"));
    }

    #[test]
    fn stdlib_indexable_adt_matcher_rejects_user_containers() {
        assert!(is_stdlib_indexable_adt_path("alloc::vec::Vec"));
        assert!(is_stdlib_indexable_adt_path("std::collections::hash::map::HashMap"));
        assert!(is_stdlib_indexable_adt_path("alloc::collections::btree::map::BTreeMap"));
        assert!(is_stdlib_indexable_adt_path("alloc::collections::vec_deque::VecDeque"));
        assert!(is_stdlib_indexable_adt_path("alloc::string::String"));
        assert!(!is_stdlib_indexable_adt_path("my_crate::MyVec"));
        assert!(!is_stdlib_indexable_adt_path("my_crate::Wrapper"));
        assert!(!is_stdlib_indexable_adt_path("std::sync::MutexGuard"));
    }
}
