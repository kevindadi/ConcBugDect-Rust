//! Library / language call-semantics models.
//!
//! Each [`CallModel`] matches a callee (by `DefId` / generic args / arity) and
//! emits inclusion constraints for the call. This is the extension point for
//! teaching the analysis about new APIs: implement [`CallModel`] and register
//! it — the solver never changes. Constraint emission (`emit`) is rustc-free
//! and unit tested per model.

extern crate rustc_hir;
extern crate rustc_middle;

use rustc_hir::def_id::DefId;
use rustc_middle::ty::{GenericArgs, TyCtxt};
use smallvec::SmallVec;

use super::constraint::ConstraintSet;
use super::loc::LocId;

pub mod arc_rc;
pub mod atomic;
pub mod index;
pub mod std_sync;
pub mod unknown;

/// Resolved location ids at a call site. `args[i]` is `None` for non-place
/// operands (e.g. constants), preserving positional alignment.
pub struct CallNodes {
    pub dest: LocId,
    pub args: SmallVec<[Option<LocId>; 4]>,
    pub mut_ref_args: SmallVec<[bool; 4]>,
    /// A fresh allocation object available to conservative models.
    pub fresh_heap: LocId,
    /// Optional dedicated pointer-variable node initialized solely to point at
    /// `fresh_heap` so `UnknownModel` can emit `Store { dst: *mut_dst, src: fp }`
    /// without feeding `nodes.dest` / `args` back into `*mut_dst`.
    pub fresh_ptr: Option<LocId>,
}

/// A library/language call-semantics plugin.
pub trait CallModel: Send + Sync {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool;

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet);
}

/// Ordered registry of specialized models plus a conservative fallback.
pub struct ModelRegistry {
    models: Vec<Box<dyn CallModel>>,
    fallback: unknown::UnknownModel,
}

impl Default for ModelRegistry {
    fn default() -> Self {
        Self::builtin()
    }
}

impl ModelRegistry {
    pub fn builtin() -> Self {
        Self {
            models: vec![
                Box::new(arc_rc::CloneModel),
                Box::new(arc_rc::ArcRcDerefModel),
                Box::new(index::IndexModel),
                Box::new(atomic::AtomicPtrStoreModel),
                Box::new(atomic::AtomicPtrLoadModel),
                Box::new(std_sync::SyncContainerNewModel),
                Box::new(std_sync::SyncValueNewModel),
                Box::new(std_sync::TransparentWrapperCopyModel),
                Box::new(std_sync::PointerRefDerefModel),
                Box::new(std_sync::SyncLockAndDerefModel),
                Box::new(std_sync::CondvarWaitModel),
                Box::new(std_sync::CellSetModel),
                Box::new(std_sync::CellReplaceModel),
                Box::new(std_sync::CellGetTakeModel),
                Box::new(std_sync::CellSwapModel),
                Box::new(std_sync::VecPushModel),
                Box::new(std_sync::ContainerIterModel),
            ],
            fallback: unknown::UnknownModel,
        }
    }

    /// Register an additional model (matched before the conservative fallback).
    pub fn register(&mut self, model: Box<dyn CallModel>) {
        self.models.push(model);
    }

    /// Find the index of the first matching specialized model without emitting
    /// constraints, allowing callers to cache `(DefId, GenericArgs, arity) -> Option<usize>`.
    pub fn find_model_index<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> Option<usize> {
        self.models
            .iter()
            .position(|m| m.matches(tcx, def_id, substs, n_args))
    }

    /// Emit constraints for the specialized model at `idx`.
    pub fn emit_by_index(&self, idx: usize, nodes: &CallNodes, out: &mut ConstraintSet) {
        self.models[idx].emit(nodes, out);
    }

    /// Apply the first matching specialized model. Returns `true` if a model
    /// handled the call; `false` means the caller should fall back to
    /// interprocedural binding or [`Self::apply_unknown`].
    pub fn try_specialized<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        substs: GenericArgs<'tcx>,
        nodes: &CallNodes,
        out: &mut ConstraintSet,
    ) -> bool {
        if let Some(idx) = self.find_model_index(tcx, def_id, substs, nodes.args.len()) {
            self.emit_by_index(idx, nodes, out);
            return true;
        }
        false
    }

    /// Apply the conservative unknown-callee model.
    pub fn apply_unknown(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        self.fallback.emit(nodes, out);
    }
}
