//! Conservative model for callees the analysis cannot see (no MIR, FFI, etc.).
//!
//! Default (sound baseline): the result gets a fresh allocation object and may
//! alias any pointer argument (`dest ⊇ arg`). Write-through `&mut` arguments
//! under the conservative alias policy is layered on in a later task.

use super::{CallModel, CallNodes, CallSig};
use crate::memory::pta::constraint::{Constraint, ConstraintSet};

pub struct UnknownModel;

impl CallModel for UnknownModel {
    fn matches<'tcx>(&self, _sig: &CallSig<'_, 'tcx>) -> bool {
        true
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        out.add(Constraint::AddressOf {
            dst: nodes.dest,
            obj: nodes.fresh_heap,
        });
        for arg in &nodes.args {
            if let Some(arg) = arg {
                out.add(Constraint::Copy {
                    dst: nodes.dest,
                    src: *arg,
                });
            }
        }
        if let Some(clo_ret) = nodes.closure_arg_ret {
            out.add(Constraint::Copy {
                dst: nodes.dest,
                src: clo_ret,
            });
        }
        let has_mut_ref = nodes
            .args
            .iter()
            .enumerate()
            .any(|(i, arg)| arg.is_some() && nodes.mut_ref_args.get(i) == Some(&true));
        if has_mut_ref
            && let Some(fp) = nodes.fresh_ptr
        {
            out.add(Constraint::AddressOf {
                dst: fp,
                obj: nodes.fresh_heap,
            });
        }
        for (i, arg) in nodes.args.iter().enumerate() {
            if nodes.mut_ref_args.get(i) == Some(&true)
                && let Some(mut_dst) = arg
            {
                if let Some(fp) = nodes.fresh_ptr {
                    out.add(Constraint::Store {
                        dst: *mut_dst,
                        src: fp,
                    });
                }
                for (j, other) in nodes.args.iter().enumerate() {
                    if j != i
                        && let Some(other_arg) = other
                    {
                        out.add(Constraint::Store {
                            dst: *mut_dst,
                            src: *other_arg,
                        });
                    }
                }
            }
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
    fn unknown_seeds_heap_and_copies_pointer_args() {
        let model = UnknownModel;
        let nodes = CallNodes {
            dest: 0,
            dest_field0: None,
            dest_field1: None,
            dest_field0_1: None,
            container_elem_addr: None,
            fresh_heap_elem_addr: None,
            deref_arg0: None,
            swap_temps: None,
            closure_arg_ret: None,
            closure_arg_ret_f0: None,
            args: smallvec![Some(1u32), None, Some(2u32)],
            mut_ref_args: smallvec![false, false, false],
            fresh_heap: 9,
            fresh_ptr: None,
        };
        let mut cs = ConstraintSet::default();
        model.emit(&nodes, &mut cs);
        assert_eq!(cs.len(), 3);
        assert!(cs
            .iter()
            .any(|c| *c == Constraint::AddressOf { dst: 0, obj: 9 }));
        assert!(cs.iter().any(|c| *c == Constraint::Copy { dst: 0, src: 1 }));
        assert!(cs.iter().any(|c| *c == Constraint::Copy { dst: 0, src: 2 }));
    }

    #[test]
    fn unknown_writes_other_args_into_mut_ref_slots() {
        let model = UnknownModel;
        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let ctx = Context::empty();
        let dest = arena.var_ctx(ctx.clone(), 0, 0, empty);
        let out_ref = arena.var_ctx(ctx.clone(), 0, 1, empty);
        let out_slot = arena.var_ctx(ctx.clone(), 0, 2, empty);
        let src_ptr = arena.var_ctx(ctx.clone(), 0, 3, empty);
        let target_obj = arena.var_ctx(ctx.clone(), 0, 4, empty);
        let loaded_out = arena.var_ctx(ctx.clone(), 0, 5, empty);
        let fresh_heap = arena.var_ctx(ctx, 0, 6, empty);

        let mut cs = ConstraintSet::default();
        cs.add(Constraint::AddressOf {
            dst: out_ref,
            obj: out_slot,
        });
        cs.add(Constraint::AddressOf {
            dst: src_ptr,
            obj: target_obj,
        });

        let nodes = CallNodes {
            dest,
            dest_field0: None,
            dest_field1: None,
            dest_field0_1: None,
            container_elem_addr: None,
            fresh_heap_elem_addr: None,
            deref_arg0: None,
            swap_temps: None,
            closure_arg_ret: None,
            closure_arg_ret_f0: None,
            args: smallvec![Some(out_ref), Some(src_ptr)],
            mut_ref_args: smallvec![true, false],
            fresh_heap,
            fresh_ptr: None,
        };
        model.emit(&nodes, &mut cs);
        cs.add(Constraint::Load {
            dst: loaded_out,
            src: out_ref,
        });

        let pts = Solver::new(arena.loc_count()).solve(&cs, &mut arena);
        assert!(pts.points_to(out_slot).contains(target_obj));
        assert!(pts.points_to(loaded_out).contains(target_obj));
    }

    #[test]
    fn unknown_writes_fresh_heap_into_single_mut_ref_slot() {
        let model = UnknownModel;
        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let ctx = Context::empty();
        let dest = arena.var_ctx(ctx.clone(), 0, 0, empty);
        let out_ref = arena.var_ctx(ctx.clone(), 0, 1, empty);
        let out_slot = arena.var_ctx(ctx.clone(), 0, 2, empty);
        let fresh_heap = arena.var_ctx(ctx.clone(), 0, 3, empty);
        let fresh_ptr = arena.var_ctx(ctx, 0, 4, empty);

        let mut cs = ConstraintSet::default();
        cs.add(Constraint::AddressOf {
            dst: out_ref,
            obj: out_slot,
        });
        let nodes = CallNodes {
            dest,
            dest_field0: None,
            dest_field1: None,
            dest_field0_1: None,
            container_elem_addr: None,
            fresh_heap_elem_addr: None,
            deref_arg0: None,
            swap_temps: None,
            closure_arg_ret: None,
            closure_arg_ret_f0: None,
            args: smallvec![Some(out_ref)],
            mut_ref_args: smallvec![true],
            fresh_heap,
            fresh_ptr: Some(fresh_ptr),
        };
        model.emit(&nodes, &mut cs);
        let pts = Solver::new(arena.loc_count()).solve(&cs, &mut arena);
        assert!(
            pts.points_to(out_slot).contains(fresh_heap),
            "1-arg &mut *mut T unknown call must write fresh_heap into *out"
        );
    }
}
