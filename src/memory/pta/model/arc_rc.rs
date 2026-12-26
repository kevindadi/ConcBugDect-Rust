//! `Arc`/`Rc`/`Weak`/channel-handle `Clone`, `Arc`/`Rc::deref`, and smart-pointer
//! weak/raw conversions (`downgrade`, `upgrade`, `get_mut`, `make_mut`, `into_raw`,
//! `from_raw`). Matches directly against pre-computed [`CallSig::path`] and
//! [`CallSig::first_subst_arg`] without redundant `tcx.def_path_str` allocations.

use super::{CallModel, CallNodes, CallSig};
use crate::memory::ownership;
use crate::memory::pta::constraint::{Constraint, ConstraintSet};

#[inline]
fn is_clone_self_ty_handle(self_ty: &str) -> bool {
    ownership::is_arc(self_ty)
        || ownership::is_rc(self_ty)
        || self_ty.starts_with("std::sync::Weak<")
        || self_ty.starts_with("alloc::sync::Weak<")
        || self_ty.starts_with("std::rc::Weak<")
        || self_ty.starts_with("alloc::rc::Weak<")
        || ((self_ty.starts_with("std::sync::mpsc::")
            || self_ty.starts_with("tokio::sync::")
            || self_ty.starts_with("crossbeam_channel::"))
            && (self_ty.contains("Sender<") || self_ty.contains("watch::Receiver<")))
}

/// `Arc::clone` / `Rc::clone` / `Weak::clone` / channel-handle `Clone::clone`:
/// the result shares the source's underlying pointee (`dest ⊇ *arg`).
pub struct CloneModel;

impl CallModel for CloneModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        if sig.n_args != 1 {
            return false;
        }
        let is_clone_path = sig.path == "core::clone::Clone::clone"
            || sig.path == "std::clone::Clone::clone"
            || sig.path.ends_with("::clone");
        if !is_clone_path {
            return false;
        }
        if let Some(self_ty) = sig.first_subst_arg()
            && is_clone_self_ty_handle(self_ty)
        {
            return true;
        }
        // Inherent `Arc::clone` / `Rc::clone` / `Weak::clone` / `Sender::clone`.
        (sig.path.starts_with("alloc::sync::Arc::")
            || sig.path.starts_with("std::sync::Arc::")
            || sig.path.starts_with("alloc::rc::Rc::")
            || sig.path.starts_with("std::rc::Rc::")
            || sig.path.starts_with("alloc::sync::Weak::")
            || sig.path.starts_with("std::sync::Weak::")
            || sig.path.starts_with("alloc::rc::Weak::")
            || sig.path.starts_with("std::rc::Weak::")
            || ((sig.path.starts_with("std::sync::mpsc::")
                || sig.path.starts_with("tokio::sync::")
                || sig.path.starts_with("crossbeam_channel::"))
                && sig.path.contains("Sender::")))
            && sig.path.ends_with("::clone")
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(Some(arg)) = nodes.args.first().copied() {
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: arg,
            });
        }
    }
}

/// `<Arc<T>/Rc<T> as Deref/DerefMut>::deref(&self) -> &T`: the result points at
/// the smart pointer's pointee.
pub struct ArcRcDerefModel;

impl CallModel for ArcRcDerefModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        if sig.n_args != 1 {
            return false;
        }
        let method = sig.path.rsplit("::").next().unwrap_or("");
        if !ownership::is_deref_method_name(method) {
            return false;
        }
        sig.first_subst_arg()
            .is_some_and(|t| ownership::is_arc(t) || ownership::is_rc(t))
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(Some(arg)) = nodes.args.first().copied() {
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: arg,
            });
            out.add(Constraint::Copy {
                dst: nodes.dest,
                src: arg,
            });
        }
    }
}

fn is_arc_rc_path(path: &str) -> bool {
    path.starts_with("alloc::sync::Arc::")
        || path.starts_with("std::sync::Arc::")
        || path.starts_with("alloc::rc::Rc::")
        || path.starts_with("std::rc::Rc::")
}

fn is_weak_path(path: &str) -> bool {
    path.starts_with("alloc::sync::Weak::")
        || path.starts_with("std::sync::Weak::")
        || path.starts_with("alloc::rc::Weak::")
        || path.starts_with("std::rc::Weak::")
}

fn is_box_path(path: &str) -> bool {
    path.starts_with("alloc::boxed::Box::") || path.starts_with("std::boxed::Box::")
}

/// `Arc/Rc::{downgrade, get_mut, make_mut, into_raw, from_raw}`, `Weak::upgrade`,
/// and `Box::from_raw`: preserve the smart-pointer heap object across weak and
/// raw-pointer conversions (populating `Option` payload `dest.0` for `upgrade`/`get_mut`).
pub struct ArcRcWeakRawModel;

impl CallModel for ArcRcWeakRawModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        if sig.n_args != 1 {
            return false;
        }
        let method = sig.path.rsplit("::").next().unwrap_or("");
        (is_arc_rc_path(sig.path)
            && matches!(
                method,
                "downgrade" | "get_mut" | "make_mut" | "into_raw" | "from_raw" | "as_ptr"
            ))
            || (is_weak_path(sig.path) && matches!(method, "upgrade" | "into_raw" | "from_raw" | "as_ptr"))
            || (is_box_path(sig.path) && method == "from_raw")
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        let Some(Some(arg0)) = nodes.args.first().copied() else {
            return;
        };
        // `Copy` handles by-value `into_raw`/`from_raw` (`pts(arg0) = { H }`),
        // `Load` handles `&Arc`/`&mut Arc`/`&Weak` (`downgrade`, `upgrade`, `get_mut`,
        // `make_mut`, `as_ptr` where `pts(arg0) = { V_ptr }` and `pts(V_ptr) = { H }`).
        out.add(Constraint::Copy {
            dst: nodes.dest,
            src: arg0,
        });
        out.add(Constraint::Load {
            dst: nodes.dest,
            src: arg0,
        });
        if let Some(f0) = nodes.dest_field0 {
            out.add(Constraint::Copy { dst: f0, src: arg0 });
            out.add(Constraint::Load { dst: f0, src: arg0 });
        }
    }

    fn needs_dest_fields(&self) -> bool {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::memory::pta::model::CallNodes;
    use smallvec::smallvec;

    #[test]
    fn clone_emits_load_from_arg() {
        let model = CloneModel;
        let nodes = CallNodes {
            dest: 0,
            dest_field0: None,
            dest_field1: None,
            dest_field0_1: None,
            container_elem_addr: None,
            deref_arg0: None,
            closure_arg_ret: None,
            closure_arg_ret_f0: None,
            args: smallvec![Some(1u32)],
            mut_ref_args: smallvec![false],
            fresh_heap: 9,
            fresh_ptr: None,
        };
        let mut cs = ConstraintSet::default();
        model.emit(&nodes, &mut cs);
        assert_eq!(cs.len(), 1);
        assert!(cs
            .iter()
            .any(|c| *c == Constraint::Load { dst: 0, src: 1 }));
    }

    #[test]
    fn clone_with_constant_arg_emits_nothing() {
        let model = CloneModel;
        let nodes = CallNodes {
            dest: 0,
            dest_field0: None,
            dest_field1: None,
            dest_field0_1: None,
            container_elem_addr: None,
            deref_arg0: None,
            closure_arg_ret: None,
            closure_arg_ret_f0: None,
            args: smallvec![None],
            mut_ref_args: smallvec![false],
            fresh_heap: 9,
            fresh_ptr: None,
        };
        let mut cs = ConstraintSet::default();
        model.emit(&nodes, &mut cs);
        assert!(cs.is_empty());
    }

    #[test]
    fn arc_deref_emits_load_from_self_arg() {
        let model = ArcRcDerefModel;
        let nodes = CallNodes {
            dest: 0,
            dest_field0: None,
            dest_field1: None,
            dest_field0_1: None,
            container_elem_addr: None,
            deref_arg0: None,
            closure_arg_ret: None,
            closure_arg_ret_f0: None,
            args: smallvec![Some(1u32)],
            mut_ref_args: smallvec![false],
            fresh_heap: 9,
            fresh_ptr: None,
        };
        let mut cs = ConstraintSet::default();
        model.emit(&nodes, &mut cs);
        assert_eq!(cs.len(), 2);
        assert!(cs
            .iter()
            .any(|c| *c == Constraint::Load { dst: 0, src: 1 }));
        assert!(cs
            .iter()
            .any(|c| *c == Constraint::Copy { dst: 0, src: 1 }));
    }

    #[test]
    fn weak_upgrade_populates_option_payload_field0() {
        let model = ArcRcWeakRawModel;
        let nodes = CallNodes {
            dest: 0,
            dest_field0: Some(10),
            dest_field1: None,
            dest_field0_1: None,
            container_elem_addr: None,
            deref_arg0: None,
            closure_arg_ret: None,
            closure_arg_ret_f0: None,
            args: smallvec![Some(1u32)],
            mut_ref_args: smallvec![false],
            fresh_heap: 9,
            fresh_ptr: None,
        };
        let mut cs = ConstraintSet::default();
        model.emit(&nodes, &mut cs);
        assert!(cs
            .iter()
            .any(|c| *c == Constraint::Load { dst: 10, src: 1 }));
        assert!(model.needs_dest_fields());
    }
}
