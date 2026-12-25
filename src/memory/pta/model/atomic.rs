//! `AtomicPtr::{store, load, swap}` models: propagate stored pointers through
//! both direct value nodes (`Copy`) and pointee cell locations (`Store`/`Load`).

extern crate rustc_hir;
extern crate rustc_middle;

use rustc_hir::def_id::DefId;
use rustc_middle::ty::{GenericArgs, TyCtxt};

use super::{CallModel, CallNodes};
use crate::memory::pta::constraint::{Constraint, ConstraintSet};

fn is_atomic_ptr_method<'tcx>(
    def_id: DefId,
    substs: GenericArgs<'tcx>,
    tcx: TyCtxt<'tcx>,
    method_suffix: &str,
) -> bool {
    let path = tcx.def_path_str_with_args(def_id, substs);
    (path.starts_with("std::sync::atomic::AtomicPtr::")
        || path.starts_with("core::sync::atomic::AtomicPtr::"))
        && path.ends_with(method_suffix)
}

pub struct AtomicPtrStoreModel;

impl CallModel for AtomicPtrStoreModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        n_args == 3 && is_atomic_ptr_method(def_id, substs, tcx, "::store")
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        let atomic = nodes.args.first().copied().flatten();
        let value = nodes.args.get(1).copied().flatten();
        if let (Some(atomic), Some(value)) = (atomic, value) {
            out.add(Constraint::Copy {
                dst: atomic,
                src: value,
            });
            out.add(Constraint::Store {
                dst: atomic,
                src: value,
            });
        }
    }
}

pub struct AtomicPtrLoadModel;

impl CallModel for AtomicPtrLoadModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        (n_args == 2 && is_atomic_ptr_method(def_id, substs, tcx, "::load"))
            || (n_args == 3 && is_atomic_ptr_method(def_id, substs, tcx, "::swap"))
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        let atomic = nodes.args.first().copied().flatten();
        if let Some(atomic) = atomic {
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: atomic,
            });
            out.add(Constraint::Copy {
                dst: nodes.dest,
                src: atomic,
            });
        }
        if nodes.args.len() == 3
            && let (Some(atomic), Some(value)) = (atomic, nodes.args.get(1).copied().flatten())
        {
            out.add(Constraint::Copy {
                dst: atomic,
                src: value,
            });
            out.add(Constraint::Store {
                dst: atomic,
                src: value,
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::memory::pta::context::Context;
    use crate::memory::pta::loc::LocArena;
    use crate::memory::pta::model::CallNodes;
    use crate::memory::pta::solver::Solver;
    use smallvec::smallvec;

    #[test]
    fn atomic_store_copies_and_stores_value_into_atomic() {
        let model = AtomicPtrStoreModel;
        let nodes = CallNodes {
            dest: 0,
            dest_field0: None,
            dest_field0_1: None,
            container_elem_addr: None,
            deref_arg0: None,
            closure_arg_ret: None,
            args: smallvec![Some(3u32), Some(4u32), None],
            mut_ref_args: smallvec![false, true, false],
            fresh_heap: 9,
            fresh_ptr: None,
        };
        let mut cs = ConstraintSet::default();
        model.emit(&nodes, &mut cs);
        assert_eq!(cs.len(), 2);
        assert!(cs
            .iter()
            .any(|c| *c == Constraint::Copy { dst: 3, src: 4 }));
        assert!(cs
            .iter()
            .any(|c| *c == Constraint::Store { dst: 3, src: 4 }));
    }

    #[test]
    fn atomic_store_then_load_propagates_pointee() {
        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let ctx = Context::empty();
        let dest = arena.var_ctx(ctx.clone(), 0, 0, empty);
        let atomic_ref = arena.var_ctx(ctx.clone(), 0, 1, empty);
        let atomic_cell = arena.var_ctx(ctx.clone(), 0, 2, empty);
        let stored_ptr = arena.var_ctx(ctx.clone(), 0, 3, empty);
        let target_obj = arena.var_ctx(ctx.clone(), 0, 4, empty);
        let loaded_ptr = arena.var_ctx(ctx.clone(), 0, 5, empty);
        let fresh_heap = arena.var_ctx(ctx, 0, 6, empty);

        let mut cs = ConstraintSet::default();
        cs.add(Constraint::AddressOf {
            dst: atomic_ref,
            obj: atomic_cell,
        });
        cs.add(Constraint::AddressOf {
            dst: stored_ptr,
            obj: target_obj,
        });

        let store_nodes = CallNodes {
            dest,
            dest_field0: None,
            dest_field0_1: None,
            container_elem_addr: None,
            deref_arg0: None,
            closure_arg_ret: None,
            args: smallvec![Some(atomic_ref), Some(stored_ptr), None],
            mut_ref_args: smallvec![false, true, false],
            fresh_heap,
            fresh_ptr: None,
        };
        AtomicPtrStoreModel.emit(&store_nodes, &mut cs);

        let load_nodes = CallNodes {
            dest: loaded_ptr,
            dest_field0: None,
            dest_field0_1: None,
            container_elem_addr: None,
            deref_arg0: None,
            closure_arg_ret: None,
            args: smallvec![Some(atomic_ref), None],
            mut_ref_args: smallvec![false, false],
            fresh_heap,
            fresh_ptr: None,
        };
        AtomicPtrLoadModel.emit(&load_nodes, &mut cs);

        let pts = Solver::new(arena.loc_count()).solve(&cs, &mut arena);
        assert!(pts.points_to(loaded_ptr).contains(&target_obj));
    }
}
