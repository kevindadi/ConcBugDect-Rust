//! Library / language call-semantics models.
//!
//! Each [`CallModel`] matches a callee (by `DefId` / generic args / arity) and
//! emits inclusion constraints for the call. This is the extension point for
//! teaching the analysis about new APIs: implement [`CallModel`] and register
//! it — the solver never changes. Constraint emission (`emit`) is rustc-free
//! and unit tested per model.

extern crate rustc_hir;
extern crate rustc_middle;

use std::cell::OnceCell;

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

/// Pre-computed call-site signature passed to [`CallModel::matches`] so the
/// registry formats `def_path` and `substs[0]` at most once per unique call
/// signature instead of once per registered model.
pub struct CallSig<'a, 'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub def_id: DefId,
    pub path: &'a str,
    pub substs: GenericArgs<'tcx>,
    pub n_args: usize,
    first_subst_arg_cache: OnceCell<Option<String>>,
}

impl<'a, 'tcx> CallSig<'a, 'tcx> {
    pub fn new(
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        path: &'a str,
        substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> Self {
        Self {
            tcx,
            def_id,
            path,
            substs,
            n_args,
            first_subst_arg_cache: OnceCell::new(),
        }
    }

    /// Lazily formatted `Debug` representation of the first generic argument
    /// (`substs[0]`), computed at most once per call signature.
    pub fn first_subst_arg(&self) -> Option<&str> {
        self.first_subst_arg_cache
            .get_or_init(|| self.substs.iter().next().map(|a| format!("{:?}", a)))
            .as_deref()
    }
}

/// Resolved location ids at a call site. `args[i]` is `None` for non-place
/// operands (e.g. constants), preserving positional alignment.
pub struct CallNodes {
    pub dest: LocId,
    /// Optional `.0` field slot of `dest` (e.g. the `Some(T)` / `Ok(T)` payload
    /// slot for stdlib calls returning `Option<T>` / `Result<T, E>`).
    pub dest_field0: Option<LocId>,
    /// Optional `.1` field slot of `dest` (e.g. the `Receiver` element of a
    /// `(Sender<T>, Receiver<T>)` channel creation tuple).
    pub dest_field1: Option<LocId>,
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
    /// Optional return-value `LocId` of a closure/coroutine argument queued at this
    /// call site (e.g. `Entry::or_insert_with`, `OnceLock::get_or_init`, `thread::spawn`).
    pub closure_arg_ret: Option<LocId>,
    /// Optional `.0` payload slot of `closure_arg_ret` (e.g. `Poll::Ready(T)` for
    /// a coroutine passed to `tokio::spawn`, or `Option::Some(T)` for `fetch_update`).
    pub closure_arg_ret_f0: Option<LocId>,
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
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool;

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet);

    /// Whether the returned reference should be tagged as a summary container
    /// index node (only for models whose `dest` holds container index slots,
    /// never raw singleton `Heap` values).
    fn marks_dest_summary(&self) -> bool {
        false
    }

    /// Whether this model populates `dest_field0` / `dest_field0_1` (e.g.
    /// `Option`/`Result`/`Entry` return payloads). Keeping this false by
    /// default avoids interning unused field nodes for ordinary calls.
    fn needs_dest_fields(&self) -> bool {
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
                Box::new(arc_rc::ArcRcWeakRawModel),
                Box::new(index::RangeIndexModel),
                Box::new(index::IndexModel),
                Box::new(atomic::AtomicPtrNewModel),
                Box::new(atomic::AtomicPtrStoreModel),
                Box::new(atomic::AtomicPtrLoadModel),
                Box::new(atomic::AtomicPtrCasModel),
                Box::new(atomic::AtomicPtrFetchUpdateModel),
                Box::new(atomic::AtomicPtrAccessModel),
                Box::new(std_sync::SyncContainerNewModel),
                Box::new(std_sync::SyncValueNewModel),
                Box::new(std_sync::BoxNewUninitModel),
                Box::new(std_sync::SliceIntoVecModel),
                Box::new(std_sync::SpawnHandleModel),
                Box::new(std_sync::JoinHandleJoinModel),
                Box::new(std_sync::ChannelCreateModel),
                Box::new(std_sync::ChannelSendModel),
                Box::new(std_sync::ChannelRecvSyncModel),
                Box::new(std_sync::ChannelRecvAsyncModel),
                Box::new(std_sync::OnceLockNewModel),
                Box::new(std_sync::OnceLockSetModel),
                Box::new(std_sync::OnceLockGetModel),
                Box::new(std_sync::OnceLockGetOrInitModel),
                Box::new(std_sync::LazyNewModel),
                Box::new(std_sync::TransparentWrapperCopyModel),
                Box::new(std_sync::PointerRefDerefModel),
                Box::new(std_sync::SyncLockAndDerefModel),
                Box::new(std_sync::CondvarWaitModel),
                Box::new(std_sync::CellSetModel),
                Box::new(std_sync::CellReplaceModel),
                Box::new(std_sync::CellGetTakeModel),
                Box::new(std_sync::CellSwapModel),
                Box::new(std_sync::RefCellReplaceModel),
                Box::new(std_sync::RefCellTakeModel),
                Box::new(std_sync::RefCellSwapModel),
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

    /// Find the index of the first matching specialized model using a
    /// pre-cached `path` string, avoiding redundant `tcx.def_path_str`
    /// allocations across registered models.
    pub fn find_model_index_with_path<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        path: &str,
        substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> Option<usize> {
        let sig = CallSig::new(tcx, def_id, path, substs, n_args);
        self.models.iter().position(|m| m.matches(&sig))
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
        let path = tcx.def_path_str(def_id);
        self.find_model_index_with_path(tcx, def_id, &path, substs, n_args)
    }

    /// Emit constraints for the specialized model at `idx`.
    pub fn emit_by_index(&self, idx: usize, nodes: &CallNodes, out: &mut ConstraintSet) {
        self.models[idx].emit(nodes, out);
    }

    /// Whether the specialized model at `idx` returns a summary container element.
    pub fn marks_dest_summary(&self, idx: usize) -> bool {
        self.models[idx].marks_dest_summary()
    }

    /// Whether the specialized model at `idx` populates `dest_field0` / `dest_field0_1`.
    pub fn needs_dest_fields(&self, idx: usize) -> bool {
        self.models[idx].needs_dest_fields()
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
