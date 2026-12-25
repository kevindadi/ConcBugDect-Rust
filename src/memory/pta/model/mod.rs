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
    /// Optional `.0` field slot of `dest` (e.g. the `Some(T)` / `Ok(T)` payload
    /// slot for stdlib calls returning `Option<T>` / `Result<T, E>`).
    pub dest_field0: Option<LocId>,
    /// Optional `.0.1` nested slot of `dest` (e.g. the value `V` in `Option<(&K, &V)>`
    /// returned by map iterators).
    pub dest_field0_1: Option<LocId>,
    /// Optional indexed element address node (`Offset(Load(arg0), [Index]) ∪
    /// Offset(arg0, [Index])`) isolating container element storage (`H_container[*]`)
    /// from the container object itself and any enclosing lock/wrapper (`Arc<Mutex<Map>>`).
    pub container_elem_addr: Option<LocId>,
    /// Optional 1-level dereference of `args[0]` (`Load { dst: tmp, src: arg0 }`)
    /// for models taking `&mut iter` or `&mut OccupiedEntry` whose pointee holds
    /// the container element address `H_container[*]`.
    pub deref_arg0: Option<LocId>,
    /// Optional return-value `LocId` of a closure argument queued at this call
    /// site (e.g. `Entry::or_insert_with(self, || val)`).
    pub closure_arg_ret: Option<LocId>,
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

    /// Whether the returned reference should be tagged as a summary container
    /// index node (only for models whose `dest` holds container index slots,
    /// never raw singleton `Heap` values).
    fn marks_dest_summary(&self) -> bool {
        false
    }

    /// Whether this model operates on a container's indexed element storage slot
    /// (`H_container[*]`) and needs `CallNodes::container_elem_addr` materialized.
    fn needs_container_elem_addr(&self) -> bool {
        false
    }

    /// Whether this model needs a 1-level deref of `args[0]` (`CallNodes::deref_arg0`).
    fn needs_deref_arg0(&self) -> bool {
        false
    }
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
                Box::new(std_sync::CollectionNewModel),
                Box::new(std_sync::ContainerIterCreateModel),
                Box::new(std_sync::VecPushModel),
                Box::new(std_sync::MapInsertModel),
                Box::new(std_sync::MapTryInsertModel),
                Box::new(std_sync::MapGetRefModel),
                Box::new(std_sync::MapRemoveModel),
                Box::new(std_sync::MapEntryModel),
                Box::new(std_sync::MapEntryOrInsertModel),
                Box::new(std_sync::MapEntryOrInsertWithModel),
                Box::new(std_sync::MapEntryPassThroughModel),
                Box::new(std_sync::OccupiedEntryRefModel),
                Box::new(std_sync::OccupiedEntryInsertModel),
                Box::new(std_sync::SliceOrDequeGetRefModel),
                Box::new(std_sync::VecPopModel),
                Box::new(std_sync::StdIteratorNextModel),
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

    /// Whether the specialized model at `idx` returns a summary container element.
    pub fn marks_dest_summary(&self, idx: usize) -> bool {
        self.models[idx].marks_dest_summary()
    }

    /// Whether the specialized model at `idx` needs `container_elem_addr` materialized.
    pub fn needs_container_elem_addr(&self, idx: usize) -> bool {
        self.models[idx].needs_container_elem_addr()
    }

    /// Whether the specialized model at `idx` needs `deref_arg0` materialized.
    pub fn needs_deref_arg0(&self, idx: usize) -> bool {
        self.models[idx].needs_deref_arg0()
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
