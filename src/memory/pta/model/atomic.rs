//! `AtomicPtr::{new, store, load, swap, compare_exchange, compare_exchange_weak,
//! fetch_update, into_inner, get_mut}` models: propagate stored pointers soundly
//! through interior-mutability `&self` atomic cells.

use super::{CallModel, CallNodes, CallSig};
use crate::memory::pta::constraint::{Constraint, ConstraintSet};

#[inline]
fn is_atomic_ptr_method(path: &str, method_suffix: &str) -> bool {
    (path.starts_with("std::sync::atomic::AtomicPtr")
        || path.starts_with("core::sync::atomic::AtomicPtr")
        || path.starts_with("std::sync::atomic::Atomic::<*mut ")
        || path.starts_with("core::sync::atomic::Atomic::<*mut ")
        || path.starts_with("std::sync::atomic::Atomic::<*const ")
        || path.starts_with("core::sync::atomic::Atomic::<*const "))
        && path.ends_with(method_suffix)
}

pub struct AtomicPtrNewModel;

impl CallModel for AtomicPtrNewModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 1 && is_atomic_ptr_method(sig.path, "::new")
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(Some(ptr)) = nodes.args.first().copied() {
            out.add(Constraint::Copy {
                dst: nodes.dest,
                src: ptr,
            });
        }
    }
}

pub struct AtomicPtrStoreModel;

impl CallModel for AtomicPtrStoreModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 3 && is_atomic_ptr_method(sig.path, "::store")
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
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        (sig.n_args == 2 && is_atomic_ptr_method(sig.path, "::load"))
            || (sig.n_args == 3 && is_atomic_ptr_method(sig.path, "::swap"))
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

/// `AtomicPtr::{compare_exchange, compare_exchange_weak}(&self, current, new, success, failure)`:
/// stores `new` (`args[2]`) into `*self` via `&self` interior mutability and loads
/// previous pointers into `Result<*mut T, *mut T>` (`dest` and `dest.0`).
pub struct AtomicPtrCasModel;

impl CallModel for AtomicPtrCasModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 5
            && (is_atomic_ptr_method(sig.path, "::compare_exchange")
                || is_atomic_ptr_method(sig.path, "::compare_exchange_weak"))
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        let Some(Some(atomic)) = nodes.args.first().copied() else {
            return;
        };
        if let Some(Some(new_val)) = nodes.args.get(2).copied() {
            out.add(Constraint::Store {
                dst: atomic,
                src: new_val,
            });
        }
        out.add(Constraint::Load {
            dst: nodes.dest,
            src: atomic,
        });
        if let Some(f0) = nodes.dest_field0 {
            out.add(Constraint::Load {
                dst: f0,
                src: atomic,
            });
        }
    }

    fn needs_dest_fields(&self) -> bool {
        true
    }
}

/// `AtomicPtr::fetch_update(&self, set_order, fetch_order, f) -> Result<*mut T, *mut T>`:
/// stores the closure's returned `Option<*mut T>` payload into `*self` and loads
/// previous values into `dest` / `dest.0`.
pub struct AtomicPtrFetchUpdateModel;

impl CallModel for AtomicPtrFetchUpdateModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 4 && is_atomic_ptr_method(sig.path, "::fetch_update")
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        let Some(Some(atomic)) = nodes.args.first().copied() else {
            return;
        };
        if let Some(clo_ret) = nodes.closure_arg_ret {
            out.add(Constraint::Store {
                dst: atomic,
                src: clo_ret,
            });
        }
        if let Some(clo_f0) = nodes.closure_arg_ret_f0 {
            out.add(Constraint::Store {
                dst: atomic,
                src: clo_f0,
            });
        }
        out.add(Constraint::Load {
            dst: nodes.dest,
            src: atomic,
        });
        if let Some(f0) = nodes.dest_field0 {
            out.add(Constraint::Load {
                dst: f0,
                src: atomic,
            });
        }
    }

    fn needs_dest_fields(&self) -> bool {
        true
    }
}

/// `AtomicPtr::{into_inner, get_mut, as_ptr}`: transparent access to the stored pointer slot.
pub struct AtomicPtrAccessModel;

impl CallModel for AtomicPtrAccessModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 1
            && (is_atomic_ptr_method(sig.path, "::into_inner")
                || is_atomic_ptr_method(sig.path, "::get_mut")
                || is_atomic_ptr_method(sig.path, "::as_ptr"))
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(Some(atomic)) = nodes.args.first().copied() {
            out.add(Constraint::Copy {
                dst: nodes.dest,
                src: atomic,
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
            dest_field1: None,
            dest_field0_1: None,
            container_elem_addr: None,
            deref_arg0: None,
            closure_arg_ret: None,
            closure_arg_ret_f0: None,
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
            dest_field1: None,
            dest_field0_1: None,
            container_elem_addr: None,
            deref_arg0: None,
            closure_arg_ret: None,
            closure_arg_ret_f0: None,
            args: smallvec![Some(atomic_ref), Some(stored_ptr), None],
            mut_ref_args: smallvec![false, true, false],
            fresh_heap,
            fresh_ptr: None,
        };
        AtomicPtrStoreModel.emit(&store_nodes, &mut cs);

        let load_nodes = CallNodes {
            dest: loaded_ptr,
            dest_field0: None,
            dest_field1: None,
            dest_field0_1: None,
            container_elem_addr: None,
            deref_arg0: None,
            closure_arg_ret: None,
            closure_arg_ret_f0: None,
            args: smallvec![Some(atomic_ref), None],
            mut_ref_args: smallvec![false, false],
            fresh_heap,
            fresh_ptr: None,
        };
        AtomicPtrLoadModel.emit(&load_nodes, &mut cs);

        let pts = Solver::new(arena.loc_count()).solve(&cs, &mut arena);
        assert!(pts.points_to(loaded_ptr).contains(target_obj));
    }

    #[test]
    fn atomic_cas_stores_new_ptr_into_atomic_cell() {
        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let ctx = Context::empty();
        let cas_dest = arena.var_ctx(ctx.clone(), 0, 0, empty);
        let atomic_ref = arena.var_ctx(ctx.clone(), 0, 1, empty);
        let atomic_cell = arena.var_ctx(ctx.clone(), 0, 2, empty);
        let new_ptr = arena.var_ctx(ctx.clone(), 0, 3, empty);
        let target_obj = arena.var_ctx(ctx.clone(), 0, 4, empty);
        let loaded_ptr = arena.var_ctx(ctx.clone(), 0, 5, empty);
        let fresh_heap = arena.var_ctx(ctx, 0, 6, empty);

        let mut cs = ConstraintSet::default();
        cs.add(Constraint::AddressOf {
            dst: atomic_ref,
            obj: atomic_cell,
        });
        cs.add(Constraint::AddressOf {
            dst: new_ptr,
            obj: target_obj,
        });

        let cas_nodes = CallNodes {
            dest: cas_dest,
            dest_field0: None,
            dest_field1: None,
            dest_field0_1: None,
            container_elem_addr: None,
            deref_arg0: None,
            closure_arg_ret: None,
            closure_arg_ret_f0: None,
            args: smallvec![Some(atomic_ref), None, Some(new_ptr), None, None],
            mut_ref_args: smallvec![false, false, false, false, false],
            fresh_heap,
            fresh_ptr: None,
        };
        AtomicPtrCasModel.emit(&cas_nodes, &mut cs);

        let load_nodes = CallNodes {
            dest: loaded_ptr,
            dest_field0: None,
            dest_field1: None,
            dest_field0_1: None,
            container_elem_addr: None,
            deref_arg0: None,
            closure_arg_ret: None,
            closure_arg_ret_f0: None,
            args: smallvec![Some(atomic_ref), None],
            mut_ref_args: smallvec![false, false],
            fresh_heap,
            fresh_ptr: None,
        };
        AtomicPtrLoadModel.emit(&load_nodes, &mut cs);

        let pts = Solver::new(arena.loc_count()).solve(&cs, &mut arena);
        assert!(pts.points_to(loaded_ptr).contains(target_obj));
    }
}
