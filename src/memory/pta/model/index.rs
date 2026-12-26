//! `Index::index` / `IndexMut::index_mut` models for slices, arrays, and `Vec`:
//!
//! - [`RangeIndexModel`] handles range subslicing (`&arr[1..]`, `&vec[..n]`),
//!   preserving container dimensionality via `Copy { dst, src: arg0 }` (matching
//!   MIR `ProjectionElem::Subslice`) so subsequent element indexing `sub[0]`
//!   resolves to `H_container[*]` rather than double-indexed `H_container[*][*]`.
//! - [`IndexModel`] handles scalar element indexing (`&arr[i]`, `&vec[i]`),
//!   reading the container's indexed element address (`H_container[*]`) and
//!   marking the destination as a summary node.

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
        sig.n_args == 2 && is_index_trait_path(sig.path) && is_range_index_call(sig)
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

/// Element indexing (`Index<usize>` / `IndexMut<usize>`): points into the
/// container's indexed element storage (`H_container[*]`).
pub struct IndexModel;

impl CallModel for IndexModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 2 && is_index_trait_path(sig.path) && !is_range_index_call(sig)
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
            deref_arg0: None,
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
            deref_arg0: None,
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
}
