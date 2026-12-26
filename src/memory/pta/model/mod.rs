//! Library and language call-semantics models for the Andersen pointer analysis.
//!
//! # Architecture & Responsibilities
//!
//! Because `CrateExpansionPolicy::allows_def_for_cir` intentionally keeps
//! standard-library (`core`, `alloc`, `std`) and third-party sync crate MIR
//! unexpanded, each [`CallModel`] plugin teaches the constraint builder the
//! pointer-flow semantics of a library API by emitting inclusion constraints
//! over [`CallNodes`]. The solver itself is completely agnostic to library
//! semantics.
//!
//! # Key Invariants
//!
//! - **Outermost `Self`-type matching**: [`CallSig::first_subst_outer_adt_path`]
//!   and [`CallSig::first_subst_ty`] inspect the *outermost* peeled `Self` type
//!   so wrapper types (e.g., `MutexGuard<Vec<T>>`, `Box<Vec<T>>`,
//!   `UserWrapper<Vec<T>>`) are never hijacked by substring matches against
//!   nested generic arguments.
//! - **Declarative aggregate field propagation**: Models that store, load, or
//!   swap values of composite type `T` declare an [`AggregateSpec`] so
//!   `builder.rs` emits prefix-inclusive `Offset` + `Store`/`Load` constraints
//!   uniformly across containers, cells, channels, and join handles without
//!   hardcoding model names in the MIR builder.
//! - **Per-call scratchpad isolation**: Models such as `Cell::swap` and
//!   `RefCell::swap` request fresh temporaries via
//!   [`CallModel::needs_swap_temps`] rather than reusing `nodes.dest` (`_0: ()`),
//!   preventing unrelated `()`-returning calls from cross-contaminating.
//! - **Testability**: Constraint emission ([`CallModel::emit`]) is pure and
//!   rustc-free so every model can be unit-tested directly against `Solver`.

extern crate rustc_hir;
extern crate rustc_middle;

use std::cell::OnceCell;

use rustc_hir::def_id::DefId;
use rustc_middle::ty::{GenericArgs, Ty, TyCtxt, TyKind};
use smallvec::SmallVec;

use super::constraint::ConstraintSet;
use super::loc::LocId;

pub mod arc_rc;
pub mod atomic;
pub mod index;
pub mod std_sync;
pub mod unknown;

/// Pre-computed call-site signature passed to [`CallModel::matches`] so the
/// registry formats `def_path`, `substs[0]`, and `substs[0]`'s outermost ADT
/// path at most once per unique call signature instead of once per model.
pub struct CallSig<'a, 'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub def_id: DefId,
    pub path: &'a str,
    pub substs: GenericArgs<'tcx>,
    pub n_args: usize,
    first_subst_arg_cache: OnceCell<Option<String>>,
    first_subst_adt_cache: OnceCell<Option<String>>,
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
            first_subst_adt_cache: OnceCell::new(),
        }
    }

    /// Returns the first generic argument as a `Ty`, if present.
    #[inline]
    pub fn first_subst_ty(&self) -> Option<Ty<'tcx>> {
        self.substs.iter().next().and_then(|a| a.as_type())
    }

    /// Lazily computed `DefId` path of the *outermost* ADT of `substs[0]`
    /// (after peeling outer `&`/`&mut` references), with no generic arguments.
    ///
    /// Returns `None` for non-ADT `Self` types (slices, arrays, raw pointers,
    /// primitives, type parameters).
    pub fn first_subst_outer_adt_path(&self) -> Option<&str> {
        self.first_subst_adt_cache
            .get_or_init(|| {
                let ty = self.first_subst_ty()?.peel_refs();
                if let TyKind::Adt(adt, _) = ty.kind() {
                    Some(self.tcx.def_path_str(adt.did()))
                } else {
                    None
                }
            })
            .as_deref()
    }

    /// Lazily formatted `Debug` representation of the first generic argument
    /// (`substs[0]`), computed at most once per call signature.
    pub fn first_subst_arg(&self) -> Option<&str> {
        self.first_subst_arg_cache
            .get_or_init(|| self.substs.iter().next().map(|a| format!("{:?}", a)))
            .as_deref()
    }
}

/// Abstract pointer slot holding a composite value `T` for declarative
/// aggregate field propagation in `builder.rs`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AggregateSlot {
    /// Call destination (`nodes.dest`), pointing to `nodes.fresh_heap`.
    Dest,
    /// First call argument (`nodes.args[0]`).
    Arg0,
    /// 1-level deref of `args[0]` (`nodes.deref_arg0`, e.g. cell/entry heap).
    DerefArg0,
    /// Container indexed element slot (`nodes.container_elem_addr`, `H_container[*]`).
    ContainerElem,
    /// Indexed element slot of `nodes.fresh_heap` (`nodes.fresh_heap_elem_addr`,
    /// e.g. `tokio::sync::watch::channel(init)`).
    FreshHeapElem,
}

/// Source of a composite value written into an [`AggregateSlot`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AggregateStoreSrc {
    /// Call argument at fixed positional index `args[idx]`.
    Arg(usize),
    /// Last positional call argument (`Vec::push` uses `1`, `Vec::insert` uses `2`).
    LastArg,
    /// Return value of a callback queued at this call site (`closure_arg_ret`,
    /// or `closure_arg_ret_f0` for coroutines / `get_or_try_init`).
    ClosureRet,
    /// Callback return value when present (`RefCell::replace_with`), otherwise
    /// positional argument `args[idx]` (`RefCell::replace`).
    ClosureRetOrArg(usize),
}

/// Destination receiving a composite value loaded from an [`AggregateSlot`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AggregateLoadDst {
    /// Direct by-value return at `nodes.dest: T` (skips references, raw pointers,
    /// and `Pin` wrappers automatically).
    Dest,
    /// Payload `T` inside an `Option<T>` or `Result<T, E>` return at `nodes.dest_field0`.
    DestField0,
    /// Payload `Item` of stdlib `Iterator::next(&mut self) -> Option<Item>`
    /// (`dest.0` for element iterators, `dest.0.1` for by-value map `(K, V)`
    /// `IntoIter`, no-op for reference-yielding iterators).
    IterNextPayload,
}

/// Declarative aggregate field-propagation specification returned by
/// [`CallModel::aggregate_spec`].
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct AggregateSpec {
    /// Propagate composite value fields from `src` into `*slot`.
    pub store: Option<(AggregateSlot, AggregateStoreSrc)>,
    /// Propagate composite value fields from `*slot` into `dst`.
    pub load: Option<(AggregateSlot, AggregateLoadDst)>,
    /// Swap composite value fields between `*deref_arg0` and `*swap_temps[0]`.
    pub swap_cells: bool,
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
    /// Offset(arg0, [Index])`, plus `Offset(AddressOf(arg0), [Index])` for
    /// by-value arrays) isolating container element storage (`H_container[*]`)
    /// from the container object itself and any enclosing lock/wrapper (`Arc<Mutex<Map>>`).
    pub container_elem_addr: Option<LocId>,
    /// Optional indexed element address node off `fresh_heap`
    /// (`Offset(AddressOf(fresh_heap), [Index])`) for constructors such as
    /// `tokio::sync::watch::channel(init)` that seed `H_chan[*]` directly.
    pub fresh_heap_elem_addr: Option<LocId>,
    /// Optional 1-level dereference of `args[0]` (`Load { dst: tmp, src: arg0 }`)
    /// for models taking `&mut iter`, `&mut OccupiedEntry`, `&Cell`, `&RefCell`,
    /// or `&OnceLock` whose pointee holds the inner heap / element address.
    pub deref_arg0: Option<LocId>,
    /// Optional dedicated fresh per-call scratchpad trio `[heap_b, val_a, val_b]`
    /// allocated via `PlaceWalk::fresh()` so unrelated `swap()` calls sharing
    /// the same `()` destination local never cross-contaminate.
    pub swap_temps: Option<[LocId; 3]>,
    /// Optional return-value `LocId` of a closure/coroutine/FnDef callback queued
    /// at this call site (e.g. `Entry::or_insert_with`, `OnceLock::get_or_init`,
    /// `thread::spawn`, `MutexGuard::map`).
    pub closure_arg_ret: Option<LocId>,
    /// Optional `.0` payload slot of `closure_arg_ret` (e.g. `Poll::Ready(T)` for
    /// a coroutine passed to `tokio::spawn`, `Result::Ok(T)` for `get_or_try_init`,
    /// or `Option::Some(T)` for `AtomicPtr::fetch_update`).
    pub closure_arg_ret_f0: Option<LocId>,
    pub args: SmallVec<[Option<LocId>; 4]>,
    pub mut_ref_args: SmallVec<[bool; 4]>,
    /// A fresh allocation object available to constructors and conservative models.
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

    /// Whether this model initializes `fresh_heap[*]` at construction time and
    /// needs `CallNodes::fresh_heap_elem_addr` materialized.
    fn needs_fresh_heap_elem_addr(&self) -> bool {
        false
    }

    /// Whether this model needs a 1-level deref of `args[0]` (`CallNodes::deref_arg0`).
    fn needs_deref_arg0(&self) -> bool {
        false
    }

    /// Whether this model needs dedicated fresh per-call scratchpads
    /// (`CallNodes::swap_temps`: `[heap_b, val_a, val_b]`).
    fn needs_swap_temps(&self) -> bool {
        false
    }

    /// Declarative specification of any composite-type (`struct`/`enum`/`tuple`/
    /// array) field-wise store/load/swap propagation required beyond the base
    /// constraints emitted by [`Self::emit`].
    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec::default()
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
                Box::new(std_sync::WatchChannelCreateModel),
                Box::new(std_sync::ChannelCreateModel),
                Box::new(std_sync::ChannelSendModel),
                Box::new(std_sync::WatchRecvBorrowModel),
                Box::new(std_sync::ChannelRecvSyncModel),
                Box::new(std_sync::ChannelRecvAsyncModel),
                Box::new(std_sync::OnceLockNewModel),
                Box::new(std_sync::OnceLockSetModel),
                Box::new(std_sync::OnceLockGetModel),
                Box::new(std_sync::OnceLockGetOrInitModel),
                Box::new(std_sync::LazyNewModel),
                Box::new(std_sync::TransparentWrapperCopyModel),
                Box::new(std_sync::PointerRefDerefModel),
                Box::new(std_sync::SyncGuardMapModel),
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

    /// Whether the specialized model at `idx` needs `fresh_heap_elem_addr` materialized.
    pub fn needs_fresh_heap_elem_addr(&self, idx: usize) -> bool {
        self.models[idx].needs_fresh_heap_elem_addr()
    }

    /// Whether the specialized model at `idx` needs `deref_arg0` materialized.
    pub fn needs_deref_arg0(&self, idx: usize) -> bool {
        self.models[idx].needs_deref_arg0()
    }

    /// Whether the specialized model at `idx` needs dedicated swap scratchpads.
    pub fn needs_swap_temps(&self, idx: usize) -> bool {
        self.models[idx].needs_swap_temps()
    }

    /// Declarative aggregate field-propagation specification for the model at `idx`.
    pub fn aggregate_spec(&self, idx: usize) -> AggregateSpec {
        self.models[idx].aggregate_spec()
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
