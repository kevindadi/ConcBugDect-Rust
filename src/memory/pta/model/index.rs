//! `Index::index` (e.g. `Vec`/slice indexing): the result aliases the
//! container. Modeled as `dest ⊇ container` (a `Copy`), matching the legacy
//! analysis behavior.

extern crate rustc_hir;
extern crate rustc_middle;

use rustc_hir::def_id::DefId;
use rustc_middle::ty::{GenericArgs, TyCtxt};

use super::{CallModel, CallNodes};
use crate::memory::ownership;
use crate::memory::pta::constraint::{Constraint, ConstraintSet};

pub struct IndexModel;

impl CallModel for IndexModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        _substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        n_args == 2 && ownership::is_index(def_id, tcx)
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
    fn index_emits_copy_from_container() {
        let model = IndexModel;
        let nodes = CallNodes {
            dest: 5,
            dest_field0: None,
            dest_field0_1: None,
            container_elem_addr: None,
            deref_arg0: None,
            closure_arg_ret: None,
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
            .any(|c| *c == Constraint::Copy { dst: 5, src: 2 }));
    }
}
