//! Explicit standard-library and sync-primitive call models so PTA remains
//! accurate and fast when `CrateExpansionPolicy::allows_def_for_cir` blocks
//! interprocedural MIR expansion into `core`/`std`/`alloc`/third-party sync crates.
//!
//! Zero-deref transparent wrappers (`TransparentWrapperCopyModel`) emit `Copy` only,
//! single-deref pointer/box/pin wrappers (`PointerRefDerefModel`) emit `Load` only,
//! and lock/guard/RefCell/OnceLock/LazyLock accessors (`SyncLockAndDerefModel`) emit
//! `Copy + Load`, avoiding spurious transitive `Load` chains in the solver.

extern crate rustc_hir;
extern crate rustc_middle;

use rustc_hir::def_id::DefId;
use rustc_middle::ty::{GenericArgs, TyCtxt};
use smallvec::SmallVec;

use super::{CallModel, CallNodes};
use crate::memory::pta::constraint::{Constraint, ConstraintSet};
use crate::memory::pta::loc::LocId;

#[inline]
fn method_of(path: &str) -> &str {
    path.rsplit("::").next().unwrap_or("")
}

#[inline]
fn is_sync_crate_prefix(path: &str) -> bool {
    path.starts_with("std::")
        || path.starts_with("core::")
        || path.starts_with("parking_lot::")
        || path.starts_with("lock_api::")
        || path.starts_with("spin::")
        || path.starts_with("tokio::sync::")
}

/// Strictly matches `core::cell::Cell` or `std::cell::Cell` (never `RefCell`,
/// `UnsafeCell`, `OnceCell`, or `LazyCell`).
#[inline]
fn is_plain_cell(path: &str) -> bool {
    if path.contains("RefCell")
        || path.contains("UnsafeCell")
        || path.contains("OnceCell")
        || path.contains("LazyCell")
    {
        return false;
    }
    path.starts_with("core::cell::Cell") || path.starts_with("std::cell::Cell")
}

#[inline]
fn is_ref_cell(path: &str) -> bool {
    path.starts_with("core::cell::RefCell") || path.starts_with("std::cell::RefCell")
}

#[inline]
fn is_unsafe_cell(path: &str) -> bool {
    path.starts_with("core::cell::UnsafeCell") || path.starts_with("std::cell::UnsafeCell")
}

#[inline]
fn is_vec_path(path: &str) -> bool {
    path.starts_with("alloc::vec::Vec") || path.starts_with("std::vec::Vec")
}

#[inline]
fn is_vec_deque_path(path: &str) -> bool {
    path.starts_with("alloc::collections::vec_deque::VecDeque")
        || path.starts_with("std::collections::vec_deque::VecDeque")
        || path.starts_with("std::collections::VecDeque")
}

#[inline]
fn is_map_path(path: &str) -> bool {
    path.starts_with("std::collections::hash::map::HashMap")
        || path.starts_with("std::collections::HashMap")
        || path.starts_with("hashbrown::map::HashMap")
        || path.starts_with("hashbrown::HashMap")
        || path.starts_with("alloc::collections::btree::map::BTreeMap")
        || path.starts_with("std::collections::btree_map::BTreeMap")
        || path.starts_with("std::collections::BTreeMap")
}

#[inline]
fn is_collection_new_path(path: &str, first_subst_ty: Option<&str>) -> bool {
    let method = method_of(path);
    if is_vec_path(path) || is_vec_deque_path(path) {
        return matches!(method, "new" | "with_capacity");
    }
    if is_map_path(path) {
        return matches!(
            method,
            "new" | "with_capacity" | "with_hasher" | "with_capacity_and_hasher"
        );
    }
    if matches!(
        path,
        "core::default::Default::default" | "std::default::Default::default"
    ) && let Some(ty) = first_subst_ty
    {
        return ty.starts_with("alloc::vec::Vec<")
            || ty.starts_with("std::vec::Vec<")
            || ty.starts_with("alloc::collections::vec_deque::VecDeque<")
            || ty.starts_with("std::collections::vec_deque::VecDeque<")
            || ty.starts_with("std::collections::hash::map::HashMap<")
            || ty.starts_with("std::collections::HashMap<")
            || ty.starts_with("hashbrown::map::HashMap<")
            || ty.starts_with("alloc::collections::btree::map::BTreeMap<")
            || ty.starts_with("std::collections::btree_map::BTreeMap<");
    }
    false
}

#[inline]
fn is_map_entry_type_path(path: &str) -> bool {
    (path.starts_with("std::collections::hash::map::")
        || path.starts_with("hashbrown::map::")
        || path.starts_with("alloc::collections::btree::map::")
        || path.starts_with("std::collections::btree_map::"))
        && (path.contains("::Entry::")
            || path.contains("::VacantEntry::")
            || path.contains("::OccupiedEntry::"))
}

#[inline]
fn is_pin_path(path: &str) -> bool {
    path.starts_with("core::pin::Pin") || path.starts_with("std::pin::Pin")
}

#[inline]
fn is_manually_drop_path(path: &str) -> bool {
    path.starts_with("core::mem::manually_drop::ManuallyDrop")
        || path.starts_with("std::mem::ManuallyDrop")
        || path.starts_with("core::mem::ManuallyDrop")
}

#[inline]
fn is_non_null_path(path: &str) -> bool {
    path.starts_with("core::ptr::non_null::NonNull")
        || path.starts_with("std::ptr::NonNull")
        || path.starts_with("core::ptr::NonNull")
}

#[inline]
fn is_box_path(path: &str) -> bool {
    path.starts_with("alloc::boxed::Box") || path.starts_with("std::boxed::Box")
}

fn is_known_deref_trait_path(path: &str) -> bool {
    matches!(
        path,
        "core::ops::deref::Deref::deref"
            | "std::ops::Deref::deref"
            | "core::ops::deref::DerefMut::deref_mut"
            | "std::ops::DerefMut::deref_mut"
    )
}

fn strip_ref_prefix(ty: &str) -> &str {
    let mut s = ty.trim_start();
    if let Some(rest) = s.strip_prefix('&') {
        s = rest.trim_start();
        if let Some(after_tick) = s.strip_prefix('\'')
            && let Some((_, rest2)) = after_tick.split_once(char::is_whitespace)
        {
            s = rest2.trim_start();
        }
        if let Some(after_mut) = s.strip_prefix("mut ") {
            s = after_mut.trim_start();
        }
    }
    s
}

fn is_collection_into_iter_self_ty(self_ty: &str) -> bool {
    let trimmed = strip_ref_prefix(self_ty);
    trimmed.starts_with('[')
        || trimmed.starts_with("alloc::vec::Vec<")
        || trimmed.starts_with("std::vec::Vec<")
        || trimmed.starts_with("alloc::collections::vec_deque::VecDeque<")
        || trimmed.starts_with("std::collections::vec_deque::VecDeque<")
        || trimmed.starts_with("std::collections::VecDeque<")
        || trimmed.starts_with("std::collections::hash::map::HashMap<")
        || trimmed.starts_with("std::collections::HashMap<")
        || trimmed.starts_with("hashbrown::map::HashMap<")
        || trimmed.starts_with("hashbrown::HashMap<")
        || trimmed.starts_with("alloc::collections::btree::map::BTreeMap<")
        || trimmed.starts_with("std::collections::btree_map::BTreeMap<")
        || trimmed.starts_with("std::collections::BTreeMap<")
}

fn is_stdlib_iter_self_ty(self_ty: &str) -> bool {
    let trimmed = strip_ref_prefix(self_ty);
    trimmed.starts_with("core::")
        || trimmed.starts_with("std::")
        || trimmed.starts_with("alloc::")
        || trimmed.starts_with("hashbrown::")
}

fn is_into_iter_path(path: &str) -> bool {
    (path.starts_with("core::iter::traits::collect::IntoIterator")
        || path.starts_with("std::iter::IntoIterator"))
        && method_of(path) == "into_iter"
}

fn is_sync_container_new_path(path: &str) -> bool {
    if !is_sync_crate_prefix(path) || method_of(path) != "new" {
        return false;
    }
    if path.contains("Guard") {
        return false;
    }
    path.contains("::Mutex")
        || path.contains("::RwLock")
        || is_ref_cell(path)
        || is_unsafe_cell(path)
        || is_plain_cell(path)
}

fn is_sync_value_new_path(path: &str) -> bool {
    if !is_sync_crate_prefix(path) || !matches!(method_of(path), "new" | "const_new") {
        return false;
    }
    path.contains("::Semaphore")
        || path.contains("::Barrier")
        || path.contains("::Condvar")
        || path.contains("::Notify")
}

fn is_transparent_wrapper_copy_path(path: &str, first_subst_ty: Option<&str>) -> bool {
    let method = method_of(path);
    if is_sync_crate_prefix(path) {
        if is_pin_path(path)
            && matches!(
                method,
                "new"
                    | "new_unchecked"
                    | "into_inner"
                    | "into_inner_unchecked"
                    | "get_ref"
                    | "get_mut"
                    | "get_unchecked_mut"
            )
        {
            return true;
        }
        if is_non_null_path(path) && matches!(method, "new" | "new_unchecked" | "as_ptr") {
            return true;
        }
        if is_unsafe_cell(path) && matches!(method, "get" | "get_mut" | "into_inner") {
            return true;
        }
        if is_plain_cell(path) && matches!(method, "as_ptr" | "get_mut") {
            return true;
        }
        if is_manually_drop_path(path)
            && matches!(method, "new" | "deref" | "deref_mut" | "into_inner")
        {
            return true;
        }
    }
    if is_box_path(path) && method == "leak" {
        return true;
    }
    if is_known_deref_trait_path(path)
        && first_subst_ty.is_some_and(|t| t.contains("ManuallyDrop<") || t.contains("vec::Vec<"))
    {
        return true;
    }
    if is_into_iter_path(path)
        && first_subst_ty.is_some_and(|t| {
            is_stdlib_iter_self_ty(t) && !is_collection_into_iter_self_ty(t)
        })
    {
        return true;
    }
    false
}

fn is_container_iter_create_path(path: &str, first_subst_ty: Option<&str>) -> bool {
    let method = method_of(path);
    if (path.starts_with("core::slice::") || path.starts_with("std::slice::"))
        && matches!(method, "iter" | "iter_mut")
    {
        return true;
    }
    if is_vec_deque_path(path) && matches!(method, "iter" | "iter_mut") {
        return true;
    }
    if is_map_path(path)
        && matches!(
            method,
            "iter" | "iter_mut" | "values" | "values_mut" | "into_values"
        )
    {
        return true;
    }
    if is_into_iter_path(path) {
        return first_subst_ty.is_some_and(is_collection_into_iter_self_ty);
    }
    false
}

fn is_pointer_ref_deref_path(path: &str, first_subst_ty: Option<&str>) -> bool {
    let method = method_of(path);
    if is_sync_crate_prefix(path) {
        if is_non_null_path(path) && matches!(method, "as_ref" | "as_mut") {
            return true;
        }
        if is_pin_path(path) && matches!(method, "as_ref" | "as_mut") {
            return true;
        }
    }
    if is_box_path(path) && matches!(method, "deref" | "deref_mut") {
        return true;
    }
    if is_known_deref_trait_path(path)
        && first_subst_ty.is_some_and(|t| t.contains("pin::Pin<") || t.contains("boxed::Box<"))
    {
        return true;
    }
    false
}

fn is_sync_lock_deref_self_ty(self_ty: &str) -> bool {
    const MARKERS: &[&str] = &[
        "MutexGuard",
        "RwLockReadGuard",
        "RwLockWriteGuard",
        "MappedMutexGuard",
        "MappedRwLockReadGuard",
        "MappedRwLockWriteGuard",
        "cell::Ref<",
        "cell::RefMut<",
        "LazyLock<",
        "LazyCell<",
        "once_cell::",
    ];
    MARKERS.iter().any(|m| self_ty.contains(m))
}

fn is_sync_lock_or_deref_path(path: &str, first_subst_ty: Option<&str>) -> bool {
    let method = method_of(path);
    if is_sync_crate_prefix(path) {
        if (path.contains("MutexGuard")
            || path.contains("RwLockReadGuard")
            || path.contains("RwLockWriteGuard")
            || path.contains("MappedMutexGuard")
            || path.contains("MappedRwLockReadGuard")
            || path.contains("MappedRwLockWriteGuard"))
            && matches!(method, "deref" | "deref_mut" | "map")
        {
            return true;
        }
        if path.contains("::Mutex")
            && !path.contains("MutexGuard")
            && matches!(method, "lock" | "lock_owned" | "try_lock" | "get_mut" | "into_inner")
        {
            return true;
        }
        if path.contains("::RwLock")
            && !path.contains("Guard")
            && matches!(
                method,
                "read"
                    | "read_owned"
                    | "write"
                    | "write_owned"
                    | "try_read"
                    | "try_write"
                    | "get_mut"
                    | "into_inner"
            )
        {
            return true;
        }
        if is_ref_cell(path)
            && matches!(
                method,
                "borrow"
                    | "borrow_mut"
                    | "try_borrow"
                    | "try_borrow_mut"
                    | "get_mut"
                    | "into_inner"
                    | "as_ptr"
            )
        {
            return true;
        }
        if (path.starts_with("core::cell::Ref") || path.starts_with("std::cell::Ref"))
            && !is_ref_cell(path)
            && matches!(method, "deref" | "deref_mut" | "map")
        {
            return true;
        }
        if is_plain_cell(path) && method == "into_inner" {
            return true;
        }
        if (path.contains("OnceLock")
            || path.contains("LazyLock")
            || path.contains("LazyCell")
            || path.contains("once_cell::"))
            && matches!(method, "deref" | "get")
        {
            return true;
        }
    }
    if is_known_deref_trait_path(path)
        && first_subst_ty.is_some_and(is_sync_lock_deref_self_ty)
    {
        return true;
    }
    false
}

fn is_condvar_wait_path(path: &str) -> bool {
    (path.starts_with("std::") || path.starts_with("parking_lot::"))
        && path.contains("Condvar")
        && matches!(
            method_of(path),
            "wait" | "wait_while" | "wait_timeout" | "wait_timeout_while"
        )
}

fn is_slice_or_deque_get_ref_path(path: &str) -> bool {
    let method = method_of(path);
    if (path.starts_with("core::slice::") || path.starts_with("std::slice::"))
        && matches!(
            method,
            "get" | "get_mut" | "first" | "first_mut" | "last" | "last_mut"
        )
    {
        return true;
    }
    if is_vec_path(path)
        && matches!(
            method,
            "get" | "get_mut" | "first" | "first_mut" | "last" | "last_mut"
        )
    {
        return true;
    }
    if is_vec_deque_path(path)
        && matches!(
            method,
            "get" | "get_mut" | "front" | "front_mut" | "back" | "back_mut"
        )
    {
        return true;
    }
    false
}

fn is_vec_or_deque_pop_path(path: &str) -> bool {
    let method = method_of(path);
    (is_vec_path(path) && method == "pop")
        || (is_vec_deque_path(path) && matches!(method, "pop_front" | "pop_back"))
}

fn is_std_iter_next_path(path: &str, first_subst_ty: Option<&str>) -> bool {
    let method = method_of(path);
    if (path.starts_with("core::iter::traits::iterator::Iterator")
        || path.starts_with("std::iter::Iterator"))
        && method == "next"
    {
        return first_subst_ty.is_some_and(is_stdlib_iter_self_ty);
    }
    if path.contains("slice::iter::Iter") && method == "next" {
        return true;
    }
    false
}

/// `Semaphore::{new, const_new}`, `Barrier::new`, `Condvar::new`, `Notify::{new, const_new}`:
/// pure value constructors for synchronization primitives that hold no user pointer.
/// Emitting no constraints leaves the destination local without a spurious heap pointee so
/// `value_flow_succ` / `stored_into` links the constructor site cleanly to the `Arc`/`Box`
/// heap slot (or stack variable) that workers actually dereference.
pub struct SyncValueNewModel;

impl CallModel for SyncValueNewModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        _substs: GenericArgs<'tcx>,
        _n_args: usize,
    ) -> bool {
        is_sync_value_new_path(&tcx.def_path_str(def_id))
    }

    fn emit(&self, _nodes: &CallNodes, _out: &mut ConstraintSet) {}
}

/// `Mutex::new`, `RwLock::new`, `RefCell::new`, `UnsafeCell::new`, `Cell::new`:
/// allocates a fresh object for the container and stores the initial inner value
/// without copying it onto the container node itself (so `Mutex::new(inner_lock)`
/// never aliases `inner_lock`).
pub struct SyncContainerNewModel;

impl CallModel for SyncContainerNewModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        _substs: GenericArgs<'tcx>,
        _n_args: usize,
    ) -> bool {
        is_sync_container_new_path(&tcx.def_path_str(def_id))
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        out.add(Constraint::AddressOf {
            dst: nodes.dest,
            obj: nodes.fresh_heap,
        });
        if let Some(Some(val)) = nodes.args.first().copied() {
            out.add(Constraint::Store {
                dst: nodes.dest,
                src: val,
            });
        }
    }
}

/// Zero-deref transparent/address-preserving wrappers (`Pin` constructors/unwraps,
/// `NonNull::{new, new_unchecked, as_ptr}`, `UnsafeCell::{get, get_mut, into_inner}`,
/// `Cell::{as_ptr, get_mut}`, `ManuallyDrop`, `Box::leak`, `slice::{iter, iter_mut}`,
/// stdlib `IntoIterator::into_iter`). Emits `Copy` only (no `Load`).
pub struct TransparentWrapperCopyModel;

impl CallModel for TransparentWrapperCopyModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        if n_args < 1 {
            return false;
        }
        let first_ty = substs.iter().next().map(|a| format!("{:?}", a));
        is_transparent_wrapper_copy_path(&tcx.def_path_str(def_id), first_ty.as_deref())
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(Some(arg0)) = nodes.args.first().copied() {
            out.add(Constraint::Copy {
                dst: nodes.dest,
                src: arg0,
            });
        }
    }
}

/// Single-deref pointer/wrapper references (`NonNull::{as_ref, as_mut}`,
/// `Pin::{as_ref, as_mut}` / `Deref`, `Box::{deref, deref_mut}` / `Deref`).
/// Emits `Load` only (no `Copy`).
pub struct PointerRefDerefModel;

impl CallModel for PointerRefDerefModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        if n_args < 1 {
            return false;
        }
        let first_ty = substs.iter().next().map(|a| format!("{:?}", a));
        is_pointer_ref_deref_path(&tcx.def_path_str(def_id), first_ty.as_deref())
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(Some(arg0)) = nodes.args.first().copied() {
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: arg0,
            });
        }
    }
}

/// Lock acquisitions, guard derefs/maps, `RefCell`/`Ref`/`RefMut`, `Cell::into_inner`,
/// and `OnceLock`/`LazyLock`/`LazyCell`/`once_cell` deref/get.
/// Emits `Copy + Load` from `arg0` to `dest`.
pub struct SyncLockAndDerefModel;

impl CallModel for SyncLockAndDerefModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        if n_args < 1 {
            return false;
        }
        let first_ty = substs.iter().next().map(|a| format!("{:?}", a));
        is_sync_lock_or_deref_path(&tcx.def_path_str(def_id), first_ty.as_deref())
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(Some(arg0)) = nodes.args.first().copied() {
            out.add(Constraint::Copy {
                dst: nodes.dest,
                src: arg0,
            });
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: arg0,
            });
        }
    }
}

/// `Condvar::{wait, wait_while, wait_timeout, wait_timeout_while}`:
/// returns the re-acquired guard passed in `arg1` (not `&self` in `arg0`).
pub struct CondvarWaitModel;

impl CallModel for CondvarWaitModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        _substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        n_args >= 2 && is_condvar_wait_path(&tcx.def_path_str(def_id))
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(Some(guard)) = nodes.args.get(1).copied() {
            out.add(Constraint::Copy {
                dst: nodes.dest,
                src: guard,
            });
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: guard,
            });
        }
    }
}

/// `Cell::set(&self, val)`.
pub struct CellSetModel;

impl CallModel for CellSetModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        _substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        let path = tcx.def_path_str(def_id);
        n_args == 2 && is_plain_cell(&path) && method_of(&path) == "set"
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let (Some(Some(cell)), Some(Some(val))) =
            (nodes.args.first().copied(), nodes.args.get(1).copied())
        {
            out.add(Constraint::Store {
                dst: cell,
                src: val,
            });
        }
    }
}

/// `Cell::replace(&self, val) -> T`.
pub struct CellReplaceModel;

impl CallModel for CellReplaceModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        _substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        let path = tcx.def_path_str(def_id);
        n_args == 2 && is_plain_cell(&path) && method_of(&path) == "replace"
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(Some(cell)) = nodes.args.first().copied() {
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: cell,
            });
            if let Some(Some(val)) = nodes.args.get(1).copied() {
                out.add(Constraint::Store {
                    dst: cell,
                    src: val,
                });
            }
        }
    }
}

/// `Cell::{get, take}(&self) -> T`.
pub struct CellGetTakeModel;

impl CallModel for CellGetTakeModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        _substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        let path = tcx.def_path_str(def_id);
        n_args == 1 && is_plain_cell(&path) && matches!(method_of(&path), "get" | "take")
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(Some(cell)) = nodes.args.first().copied() {
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: cell,
            });
        }
    }
}

/// `Cell::swap(&self, other: &Cell<T>)`.
pub struct CellSwapModel;

impl CallModel for CellSwapModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        _substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        let path = tcx.def_path_str(def_id);
        n_args == 2 && is_plain_cell(&path) && method_of(&path) == "swap"
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let (Some(Some(a)), Some(Some(b))) =
            (nodes.args.first().copied(), nodes.args.get(1).copied())
        {
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: a,
            });
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: b,
            });
            out.add(Constraint::Store {
                dst: a,
                src: nodes.dest,
            });
            out.add(Constraint::Store {
                dst: b,
                src: nodes.dest,
            });
        }
    }
}

/// `Vec::{new, with_capacity}`, `VecDeque::{new, with_capacity}`,
/// `HashMap::{new, with_capacity, with_hasher, with_capacity_and_hasher}`,
/// `BTreeMap::new`, and `Default::default` for those collections:
/// allocates a fresh abstract container object without copying unrelated
/// constructor arguments (capacity, hasher) into the container.
pub struct CollectionNewModel;

impl CallModel for CollectionNewModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        substs: GenericArgs<'tcx>,
        _n_args: usize,
    ) -> bool {
        let first_ty = substs.iter().next().map(|a| format!("{:?}", a));
        is_collection_new_path(&tcx.def_path_str(def_id), first_ty.as_deref())
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        out.add(Constraint::AddressOf {
            dst: nodes.dest,
            obj: nodes.fresh_heap,
        });
    }
}

/// Container iterator constructors (`slice::{iter, iter_mut}`,
/// `VecDeque::{iter, iter_mut}`, `HashMap`/`BTreeMap::{iter, iter_mut, values,
/// values_mut, into_values}`, stdlib `IntoIterator::into_iter`): binds the
/// iterator object strictly to the container's `[Index]`-projected element
/// address (`{ H_container[*], V_container[*] }`), preserving element flow
/// across by-value container moves while staying completely isolated from any
/// enclosing lock (`Arc<Mutex<HashMap>>`).
pub struct ContainerIterCreateModel;

impl CallModel for ContainerIterCreateModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        if n_args != 1 {
            return false;
        }
        let first_ty = substs.iter().next().map(|a| format!("{:?}", a));
        is_container_iter_create_path(&tcx.def_path_str(def_id), first_ty.as_deref())
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(elem_addr) = nodes.container_elem_addr {
            out.add(Constraint::Copy {
                dst: nodes.dest,
                src: elem_addr,
            });
        }
    }

    fn needs_container_elem_addr(&self) -> bool {
        true
    }
}

/// `Vec::{push, insert}` and `VecDeque::{push_back, push_front, insert}`.
///
/// Stores elements into the container's indexed element slot (`H_vec[*]`) via
/// `container_elem_addr` so elements never pollute the container object itself
/// or an enclosing lock (`Arc<Mutex<Vec<Arc<Mutex<T>>>>>`).
pub struct VecPushModel;

impl CallModel for VecPushModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        _substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        let path = tcx.def_path_str(def_id);
        let method = method_of(&path);
        if is_vec_path(&path) {
            return (n_args == 2 && method == "push") || (n_args == 3 && method == "insert");
        }
        if is_vec_deque_path(&path) {
            return (n_args == 2 && matches!(method, "push_back" | "push_front"))
                || (n_args == 3 && method == "insert");
        }
        false
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        let val_idx = if nodes.args.len() >= 3 { 2 } else { 1 };
        let dst = nodes
            .container_elem_addr
            .or_else(|| nodes.args.first().copied().flatten());
        if let (Some(dst), Some(Some(val))) = (dst, nodes.args.get(val_idx).copied()) {
            out.add(Constraint::Store { dst, src: val });
        }
    }

    fn needs_container_elem_addr(&self) -> bool {
        true
    }
}

/// `HashMap::insert` and `BTreeMap::insert` (`(&mut self, key, val) -> Option<V>`):
/// stores the inserted value into `H_map[*]` and loads any previously stored
/// value into the returned by-value `Option<V>`.
pub struct MapInsertModel;

impl CallModel for MapInsertModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        _substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        let path = tcx.def_path_str(def_id);
        n_args == 3 && is_map_path(&path) && method_of(&path) == "insert"
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        let slot = nodes
            .container_elem_addr
            .or_else(|| nodes.args.first().copied().flatten());
        if let Some(elem_addr) = slot {
            if let Some(Some(val)) = nodes.args.get(2).copied() {
                out.add(Constraint::Store {
                    dst: elem_addr,
                    src: val,
                });
            }
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: elem_addr,
            });
            if let Some(f0) = nodes.dest_field0 {
                out.add(Constraint::Load {
                    dst: f0,
                    src: elem_addr,
                });
            }
        }
    }

    fn needs_container_elem_addr(&self) -> bool {
        true
    }
}

/// `HashMap::try_insert` (`(&mut self, key, val) -> Result<&mut V, OccupiedError>`):
/// stores `val` into `H_map[*]` and returns a reference (`&mut V`) pointing to `H_map[*]`.
pub struct MapTryInsertModel;

impl CallModel for MapTryInsertModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        _substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        let path = tcx.def_path_str(def_id);
        n_args == 3 && is_map_path(&path) && method_of(&path) == "try_insert"
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        let slot = nodes
            .container_elem_addr
            .or_else(|| nodes.args.first().copied().flatten());
        if let Some(elem_addr) = slot {
            if let Some(Some(val)) = nodes.args.get(2).copied() {
                out.add(Constraint::Store {
                    dst: elem_addr,
                    src: val,
                });
            }
            out.add(Constraint::Copy {
                dst: nodes.dest,
                src: elem_addr,
            });
            if let Some(f0) = nodes.dest_field0 {
                out.add(Constraint::Copy {
                    dst: f0,
                    src: elem_addr,
                });
            }
        }
    }

    fn needs_container_elem_addr(&self) -> bool {
        true
    }
}

/// `HashMap::{get, get_mut}` and `BTreeMap::{get, get_mut}` (`(&self, &key) -> Option<&V>`):
/// returns a reference pointing to `H_map[*]` in both `dest` and its `Some`
/// payload `dest.0`, preserving exact reference indirection for `*r`,
/// `Arc::clone(r)`, `*get_mut = v`, and `Box<dyn Trait>` derefs without
/// tainting individual stored singletons as summary allocations.
pub struct MapGetRefModel;

impl CallModel for MapGetRefModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        _substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        let path = tcx.def_path_str(def_id);
        n_args == 2 && is_map_path(&path) && matches!(method_of(&path), "get" | "get_mut")
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        let slot = nodes
            .container_elem_addr
            .or_else(|| nodes.args.first().copied().flatten());
        if let Some(elem_addr) = slot {
            out.add(Constraint::Copy {
                dst: nodes.dest,
                src: elem_addr,
            });
            if let Some(f0) = nodes.dest_field0 {
                out.add(Constraint::Copy {
                    dst: f0,
                    src: elem_addr,
                });
            }
        }
    }

    fn needs_container_elem_addr(&self) -> bool {
        true
    }
}

/// `HashMap::remove` and `BTreeMap::remove` (`(&mut self, &key) -> Option<V>`):
/// loads by-value elements stored in `H_map[*]` into `dest` and `dest.0`.
pub struct MapRemoveModel;

impl CallModel for MapRemoveModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        _substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        let path = tcx.def_path_str(def_id);
        n_args == 2 && is_map_path(&path) && method_of(&path) == "remove"
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        let slot = nodes
            .container_elem_addr
            .or_else(|| nodes.args.first().copied().flatten());
        if let Some(elem_addr) = slot {
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: elem_addr,
            });
            if let Some(f0) = nodes.dest_field0 {
                out.add(Constraint::Load {
                    dst: f0,
                    src: elem_addr,
                });
            }
        }
    }

    fn needs_container_elem_addr(&self) -> bool {
        true
    }
}

/// `HashMap::entry` and `BTreeMap::entry` (`(&mut self, key) -> Entry<'_, K, V>`):
/// binds both the `Entry` enum slot and its variant payload `dest.0`
/// (`Entry::Occupied(o)` / `Entry::Vacant(v)`) to the map's indexed element
/// address `H_map[*]`.
pub struct MapEntryModel;

impl CallModel for MapEntryModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        _substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        let path = tcx.def_path_str(def_id);
        n_args == 2 && is_map_path(&path) && method_of(&path) == "entry"
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        let slot = nodes
            .container_elem_addr
            .or_else(|| nodes.args.first().copied().flatten());
        if let Some(elem_addr) = slot {
            out.add(Constraint::Copy {
                dst: nodes.dest,
                src: elem_addr,
            });
            if let Some(f0) = nodes.dest_field0 {
                out.add(Constraint::Copy {
                    dst: f0,
                    src: elem_addr,
                });
            }
        }
    }

    fn needs_container_elem_addr(&self) -> bool {
        true
    }
}

/// `Entry::or_insert(self, val) -> &mut V` and `VacantEntry::insert(self, val) -> &mut V`:
/// writes `val` directly into `*entry` (`H_map[*]`) and returns `&mut V` (`Copy` of `entry`).
pub struct MapEntryOrInsertModel;

impl CallModel for MapEntryOrInsertModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        _substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        let path = tcx.def_path_str(def_id);
        n_args == 2
            && is_map_entry_type_path(&path)
            && ((path.contains("::Entry::") && method_of(&path) == "or_insert")
                || (path.contains("::VacantEntry::") && method_of(&path) == "insert"))
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        let Some(Some(entry)) = nodes.args.first().copied() else {
            return;
        };
        if let Some(Some(val)) = nodes.args.get(1).copied() {
            out.add(Constraint::Store {
                dst: entry,
                src: val,
            });
        }
        out.add(Constraint::Copy {
            dst: nodes.dest,
            src: entry,
        });
    }
}

/// `Entry::{or_insert_with, or_insert_with_key}(self, f) -> &mut V`:
/// stores the closure argument's return value (`closure_arg_ret`, not the closure
/// environment heap!) into `*entry` (`H_map[*]`) and returns `&mut V`.
pub struct MapEntryOrInsertWithModel;

impl CallModel for MapEntryOrInsertWithModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        _substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        let path = tcx.def_path_str(def_id);
        n_args == 2
            && is_map_entry_type_path(&path)
            && path.contains("::Entry::")
            && matches!(method_of(&path), "or_insert_with" | "or_insert_with_key")
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        let Some(Some(entry)) = nodes.args.first().copied() else {
            return;
        };
        if let Some(clo_ret) = nodes.closure_arg_ret {
            out.add(Constraint::Store {
                dst: entry,
                src: clo_ret,
            });
        }
        out.add(Constraint::Copy {
            dst: nodes.dest,
            src: entry,
        });
    }
}

/// `Entry::or_default(self) -> &mut V` and `OccupiedEntry::into_mut(self) -> &mut V`.
pub struct MapEntryPassThroughModel;

impl CallModel for MapEntryPassThroughModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        _substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        let path = tcx.def_path_str(def_id);
        n_args == 1
            && is_map_entry_type_path(&path)
            && ((path.contains("::Entry::") && method_of(&path) == "or_default")
                || (path.contains("::OccupiedEntry::") && method_of(&path) == "into_mut"))
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(Some(entry)) = nodes.args.first().copied() {
            out.add(Constraint::Copy {
                dst: nodes.dest,
                src: entry,
            });
        }
    }
}

/// `OccupiedEntry::{get(&self) -> &V, get_mut(&mut self) -> &mut V, remove(self) -> V}`:
/// peels 1 level of indirection (`Load`): for `&self`/`&mut self`, yields `{ H_map[*] }`;
/// for by-value `remove(self)`, reads the stored element `V` from `H_map[*]`.
pub struct OccupiedEntryRefModel;

impl CallModel for OccupiedEntryRefModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        _substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        let path = tcx.def_path_str(def_id);
        n_args == 1
            && is_map_entry_type_path(&path)
            && path.contains("::OccupiedEntry::")
            && matches!(method_of(&path), "get" | "get_mut" | "remove")
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(Some(entry)) = nodes.args.first().copied() {
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: entry,
            });
        }
    }
}

/// `OccupiedEntry::insert(&mut self, val) -> V`:
/// peels `&mut self` via `deref_arg0` (`{ H_map[*] }`), writes `val` into `H_map[*]`,
/// and loads previous elements into by-value return `dest`.
pub struct OccupiedEntryInsertModel;

impl CallModel for OccupiedEntryInsertModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        _substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        let path = tcx.def_path_str(def_id);
        n_args == 2
            && is_map_entry_type_path(&path)
            && path.contains("::OccupiedEntry::")
            && method_of(&path) == "insert"
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        let Some(slot) = nodes.deref_arg0 else {
            return;
        };
        if let Some(Some(val)) = nodes.args.get(1).copied() {
            out.add(Constraint::Store {
                dst: slot,
                src: val,
            });
        }
        out.add(Constraint::Load {
            dst: nodes.dest,
            src: slot,
        });
    }

    fn needs_deref_arg0(&self) -> bool {
        true
    }
}

/// `slice::{get, get_mut, first, first_mut, last, last_mut}` and
/// `VecDeque::{get, get_mut, front, front_mut, back, back_mut}`:
/// return `Option<&T>` / `Option<&mut T>` pointing to `H_container[*]`.
pub struct SliceOrDequeGetRefModel;

impl CallModel for SliceOrDequeGetRefModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        _substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        n_args >= 1 && is_slice_or_deque_get_ref_path(&tcx.def_path_str(def_id))
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(elem_addr) = nodes.container_elem_addr {
            out.add(Constraint::Copy {
                dst: nodes.dest,
                src: elem_addr,
            });
            if let Some(f0) = nodes.dest_field0 {
                out.add(Constraint::Copy {
                    dst: f0,
                    src: elem_addr,
                });
            }
        }
    }

    fn needs_container_elem_addr(&self) -> bool {
        true
    }
}

/// `Vec::pop` and `VecDeque::{pop_front, pop_back}` (`(&mut self) -> Option<T>`):
/// load by-value elements stored in `H_container[*]`.
pub struct VecPopModel;

impl CallModel for VecPopModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        _substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        n_args == 1 && is_vec_or_deque_pop_path(&tcx.def_path_str(def_id))
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(elem_addr) = nodes.container_elem_addr {
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: elem_addr,
            });
            if let Some(f0) = nodes.dest_field0 {
                out.add(Constraint::Load {
                    dst: f0,
                    src: elem_addr,
                });
            }
        }
    }

    fn needs_container_elem_addr(&self) -> bool {
        true
    }
}

/// Stdlib `Iterator::next(&mut self)` (including `hashbrown`) and
/// `slice::iter::Iter::next(&mut self)`:
/// peels `&mut iter` via `deref_arg0` (`{ H_container[*], V_container[*] }`,
/// strictly `[Index]`-tagged) and emits `Copy` (for `Option<&V>` /
/// `Option<(&K, &V)>`) and `Load` (for by-value `IntoIter` / `IntoValues`)
/// into `dest`, `dest.0`, and `dest.0.1` without touching empty-path outer locks.
pub struct StdIteratorNextModel;

impl CallModel for StdIteratorNextModel {
    fn matches<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        substs: GenericArgs<'tcx>,
        n_args: usize,
    ) -> bool {
        if n_args != 1 {
            return false;
        }
        let first_ty = substs.iter().next().map(|a| format!("{:?}", a));
        is_std_iter_next_path(&tcx.def_path_str(def_id), first_ty.as_deref())
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        let Some(elem_ref) = nodes.deref_arg0 else {
            return;
        };
        let mut targets: SmallVec<[LocId; 3]> = SmallVec::new();
        targets.push(nodes.dest);
        if let Some(f0) = nodes.dest_field0 {
            targets.push(f0);
        }
        if let Some(f0_1) = nodes.dest_field0_1 {
            targets.push(f0_1);
        }
        for &dst in &targets {
            out.add(Constraint::Copy { dst, src: elem_ref });
            out.add(Constraint::Load { dst, src: elem_ref });
        }
    }

    fn needs_deref_arg0(&self) -> bool {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::memory::pta::context::Context;
    use crate::memory::pta::loc::LocArena;
    use crate::memory::pta::solver::Solver;
    use smallvec::smallvec;

    #[test]
    fn transparent_wrapper_emits_copy_only_and_pointer_ref_emits_load_only() {
        assert!(is_transparent_wrapper_copy_path("core::pin::Pin::new_unchecked", None));
        assert!(is_transparent_wrapper_copy_path("core::ptr::non_null::NonNull::as_ptr", None));
        assert!(is_transparent_wrapper_copy_path("core::cell::UnsafeCell::get", None));
        assert!(is_transparent_wrapper_copy_path("core::cell::Cell::as_ptr", None));
        assert!(is_transparent_wrapper_copy_path(
            "core::ops::deref::Deref::deref",
            Some("core::mem::ManuallyDrop<i32>")
        ));
        assert!(is_container_iter_create_path("std::slice::iter", None));
        assert!(is_container_iter_create_path(
            "core::iter::traits::collect::IntoIterator::into_iter",
            Some("&alloc::vec::Vec<i32>")
        ));
        assert!(!is_container_iter_create_path(
            "core::iter::traits::collect::IntoIterator::into_iter",
            Some("my_crate::MyContainer")
        ));

        let mut copy_cs = ConstraintSet::default();
        TransparentWrapperCopyModel.emit(
            &CallNodes {
                dest: 0,
                dest_field0: None,
                dest_field0_1: None,
                container_elem_addr: None,
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(1u32)],
                mut_ref_args: smallvec![false],
                fresh_heap: 9,
                fresh_ptr: None,
            },
            &mut copy_cs,
        );
        assert_eq!(copy_cs.len(), 1);
        assert!(copy_cs.iter().any(|c| *c == Constraint::Copy { dst: 0, src: 1 }));
        assert!(!copy_cs.iter().any(|c| matches!(c, Constraint::Load { .. })));

        assert!(is_pointer_ref_deref_path("core::ptr::non_null::NonNull::as_ref", None));
        assert!(is_pointer_ref_deref_path("core::pin::Pin::as_mut", None));
        assert!(is_pointer_ref_deref_path(
            "core::ops::deref::Deref::deref",
            Some("core::pin::Pin<&mut i32>")
        ));
        assert!(is_pointer_ref_deref_path(
            "core::ops::deref::Deref::deref",
            Some("alloc::boxed::Box<i32>")
        ));

        let mut load_cs = ConstraintSet::default();
        PointerRefDerefModel.emit(
            &CallNodes {
                dest: 0,
                dest_field0: None,
                dest_field0_1: None,
                container_elem_addr: None,
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(1u32)],
                mut_ref_args: smallvec![false],
                fresh_heap: 9,
                fresh_ptr: None,
            },
            &mut load_cs,
        );
        assert_eq!(load_cs.len(), 1);
        assert!(load_cs.iter().any(|c| *c == Constraint::Load { dst: 0, src: 1 }));
        assert!(!load_cs.iter().any(|c| matches!(c, Constraint::Copy { .. })));
    }

    #[test]
    fn sync_container_new_does_not_alias_inner_lock() {
        assert!(is_sync_container_new_path("std::sync::poison::mutex::Mutex::new"));
        assert!(is_sync_container_new_path("std::sync::RwLock::new"));
        assert!(is_sync_container_new_path("core::cell::RefCell::new"));
        assert!(is_sync_container_new_path("core::cell::UnsafeCell::new"));
        assert!(is_sync_container_new_path("core::cell::Cell::new"));
        assert!(!is_sync_container_new_path("std::sync::poison::mutex::MutexGuard::new"));

        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let ctx = Context::empty();
        let outer = arena.var_ctx(ctx.clone(), 0, 0, empty);
        let outer_heap = arena.var_ctx(ctx.clone(), 0, 1, empty);
        let inner = arena.var_ctx(ctx.clone(), 0, 2, empty);
        let inner_heap = arena.var_ctx(ctx.clone(), 0, 3, empty);
        let guard = arena.var_ctx(ctx, 0, 4, empty);

        let mut cs = ConstraintSet::default();
        cs.add(Constraint::AddressOf {
            dst: inner,
            obj: inner_heap,
        });
        SyncContainerNewModel.emit(
            &CallNodes {
                dest: outer,
                dest_field0: None,
                dest_field0_1: None,
                container_elem_addr: None,
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(inner)],
                mut_ref_args: smallvec![false],
                fresh_heap: outer_heap,
                fresh_ptr: None,
            },
            &mut cs,
        );
        SyncLockAndDerefModel.emit(
            &CallNodes {
                dest: guard,
                dest_field0: None,
                dest_field0_1: None,
                container_elem_addr: None,
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(outer)],
                mut_ref_args: smallvec![false],
                fresh_heap: 99,
                fresh_ptr: None,
            },
            &mut cs,
        );

        let res = Solver::new(arena.loc_count()).solve(&cs, &mut arena);
        assert!(res.points_to(outer).contains(&outer_heap));
        assert!(!res.points_to(outer).contains(&inner_heap));
        assert!(res.points_to(guard).contains(&outer_heap));
        assert!(res.points_to(guard).contains(&inner_heap));
    }

    #[test]
    fn condvar_wait_forwards_guard_arg1_not_condvar_arg0() {
        assert!(is_condvar_wait_path("std::sync::Condvar::wait"));
        assert!(is_condvar_wait_path("std::sync::Condvar::wait_while"));
        assert!(!is_condvar_wait_path("parking_lot::Condvar::wait_for"));

        let mut cs = ConstraintSet::default();
        CondvarWaitModel.emit(
            &CallNodes {
                dest: 0,
                dest_field0: None,
                dest_field0_1: None,
                container_elem_addr: None,
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(1u32), Some(2u32)],
                mut_ref_args: smallvec![false, false],
                fresh_heap: 9,
                fresh_ptr: None,
            },
            &mut cs,
        );
        assert_eq!(cs.len(), 2);
        assert!(cs.iter().any(|c| *c == Constraint::Copy { dst: 0, src: 2 }));
        assert!(cs.iter().any(|c| *c == Constraint::Load { dst: 0, src: 2 }));
        assert!(!cs.iter().any(|c| matches!(c, Constraint::Copy { src: 1, .. } | Constraint::Load { src: 1, .. })));
    }

    #[test]
    fn cell_models_propagate_values_through_cell_heap() {
        assert!(is_plain_cell("core::cell::Cell::set"));
        assert!(is_plain_cell("std::cell::Cell::swap"));
        assert!(!is_plain_cell("core::cell::RefCell::replace"));
        assert!(!is_plain_cell("core::cell::UnsafeCell::get"));
        assert!(!is_plain_cell("core::cell::OnceCell::get"));
        assert!(!is_plain_cell("core::cell::LazyCell::get"));

        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let ctx = Context::empty();
        let cell_a = arena.var_ctx(ctx.clone(), 0, 0, empty);
        let cell_a_obj = arena.var_ctx(ctx.clone(), 0, 1, empty);
        let cell_b = arena.var_ctx(ctx.clone(), 0, 2, empty);
        let cell_b_obj = arena.var_ctx(ctx.clone(), 0, 3, empty);
        let val = arena.var_ctx(ctx.clone(), 0, 4, empty);
        let target = arena.var_ctx(ctx.clone(), 0, 5, empty);
        let swap_tmp = arena.var_ctx(ctx.clone(), 0, 6, empty);
        let out_b = arena.var_ctx(ctx, 0, 7, empty);

        let mut cs = ConstraintSet::default();
        cs.add(Constraint::AddressOf { dst: cell_a, obj: cell_a_obj });
        cs.add(Constraint::AddressOf { dst: cell_b, obj: cell_b_obj });
        cs.add(Constraint::AddressOf { dst: val, obj: target });

        CellSetModel.emit(
            &CallNodes {
                dest: 99,
                dest_field0: None,
                dest_field0_1: None,
                container_elem_addr: None,
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(cell_a), Some(val)],
                mut_ref_args: smallvec![false, false],
                fresh_heap: 98,
                fresh_ptr: None,
            },
            &mut cs,
        );
        CellSwapModel.emit(
            &CallNodes {
                dest: swap_tmp,
                dest_field0: None,
                dest_field0_1: None,
                container_elem_addr: None,
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(cell_a), Some(cell_b)],
                mut_ref_args: smallvec![false, false],
                fresh_heap: 97,
                fresh_ptr: None,
            },
            &mut cs,
        );
        CellGetTakeModel.emit(
            &CallNodes {
                dest: out_b,
                dest_field0: None,
                dest_field0_1: None,
                container_elem_addr: None,
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(cell_b)],
                mut_ref_args: smallvec![false],
                fresh_heap: 96,
                fresh_ptr: None,
            },
            &mut cs,
        );

        let res = Solver::new(arena.loc_count()).solve(&cs, &mut arena);
        assert!(res.points_to(out_b).contains(&target));

        let mut repl_cs = ConstraintSet::default();
        CellReplaceModel.emit(
            &CallNodes {
                dest: 0,
                dest_field0: None,
                dest_field0_1: None,
                container_elem_addr: None,
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(1u32), Some(2u32)],
                mut_ref_args: smallvec![false, false],
                fresh_heap: 9,
                fresh_ptr: None,
            },
            &mut repl_cs,
        );
        assert!(repl_cs.iter().any(|c| *c == Constraint::Load { dst: 0, src: 1 }));
        assert!(repl_cs.iter().any(|c| *c == Constraint::Store { dst: 1, src: 2 }));
    }

    #[test]
    fn deref_trait_self_ty_matcher_covers_guards_and_wrappers() {
        assert!(is_known_deref_trait_path("core::ops::deref::Deref::deref"));
        assert!(is_known_deref_trait_path("std::ops::DerefMut::deref_mut"));
        assert!(!is_known_deref_trait_path("my_crate::Foo::deref"));

        assert!(is_sync_lock_deref_self_ty("std::sync::MutexGuard<'_, i32>"));
        assert!(is_sync_lock_deref_self_ty("tokio::sync::mutex::MappedMutexGuard<'_, i32>"));
        assert!(is_sync_lock_deref_self_ty("core::cell::Ref<'_, i32>"));
        assert!(is_sync_lock_deref_self_ty("core::cell::RefMut<'_, i32>"));
        assert!(is_sync_lock_deref_self_ty("std::sync::LazyLock<i32>"));
        assert!(!is_sync_lock_deref_self_ty("core::pin::Pin<&mut i32>"));
        assert!(!is_sync_lock_deref_self_ty("alloc::boxed::Box<i32>"));
        assert!(!is_sync_lock_deref_self_ty("core::mem::ManuallyDrop<i32>"));
        assert!(!is_sync_lock_deref_self_ty("my_crate::CustomWrapper<i32>"));
    }

    #[test]
    fn vec_push_and_container_iter_models_propagate_elements() {
        use crate::memory::pta::loc::{AllocSite, ProjElem};

        assert!(is_slice_or_deque_get_ref_path("core::slice::<impl [T]>::get"));
        assert!(is_slice_or_deque_get_ref_path("alloc::vec::Vec::get"));
        assert!(is_vec_or_deque_pop_path("alloc::vec::Vec::pop"));
        assert!(is_std_iter_next_path(
            "core::iter::traits::iterator::Iterator::next",
            Some("core::slice::iter::Iter<'_, i32>")
        ));
        assert!(!is_std_iter_next_path(
            "core::iter::traits::iterator::Iterator::next",
            Some("my_crate::MyIter")
        ));
        assert!(!is_std_iter_next_path("std::slice::iter", None));

        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let idx = arena.extend_path(empty, ProjElem::Index);
        let f0 = arena.extend_path(empty, ProjElem::Field(0));
        let ctx = Context::empty();
        let vec_slot = arena.var_ctx(ctx.clone(), 0, 0, empty);
        let vec_heap = arena.heap(AllocSite { func: 0, bb: 0, idx: 1 }, empty);
        let vec_ref = arena.var_ctx(ctx.clone(), 0, 1, empty);
        let elem = arena.var_ctx(ctx.clone(), 0, 2, empty);
        let elem_obj = arena.heap(AllocSite { func: 0, bb: 1, idx: 1 }, empty);
        let load_v = arena.var_ctx(ctx.clone(), 0, 3, empty);
        let elem_addr = arena.var_ctx(ctx.clone(), 0, 4, empty);
        let iter = arena.var_ctx(ctx.clone(), 0, 5, empty);
        let iter_ref = arena.var_ctx(ctx.clone(), 0, 6, empty);
        let deref_iter = arena.var_ctx(ctx.clone(), 0, 7, empty);
        let item = arena.var_ctx(ctx.clone(), 0, 8, empty);
        let item_f0 = arena.var_ctx(ctx, 0, 8, f0);

        let mut cs = ConstraintSet::default();
        cs.add(Constraint::AddressOf { dst: vec_slot, obj: vec_heap });
        cs.add(Constraint::AddressOf { dst: vec_ref, obj: vec_slot });
        cs.add(Constraint::AddressOf { dst: elem, obj: elem_obj });
        cs.add(Constraint::Load { dst: load_v, src: vec_ref });
        cs.add(Constraint::Offset { dst: elem_addr, src: load_v, suffix: idx });
        cs.add(Constraint::Offset { dst: elem_addr, src: vec_ref, suffix: idx });

        VecPushModel.emit(
            &CallNodes {
                dest: 99,
                dest_field0: None,
                dest_field0_1: None,
                container_elem_addr: Some(elem_addr),
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(vec_ref), Some(elem)],
                mut_ref_args: smallvec![true, false],
                fresh_heap: 98,
                fresh_ptr: None,
            },
            &mut cs,
        );
        ContainerIterCreateModel.emit(
            &CallNodes {
                dest: iter,
                dest_field0: None,
                dest_field0_1: None,
                container_elem_addr: Some(elem_addr),
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(vec_ref)],
                mut_ref_args: smallvec![false],
                fresh_heap: 97,
                fresh_ptr: None,
            },
            &mut cs,
        );
        cs.add(Constraint::AddressOf { dst: iter_ref, obj: iter });
        cs.add(Constraint::Load { dst: deref_iter, src: iter_ref });
        StdIteratorNextModel.emit(
            &CallNodes {
                dest: item,
                dest_field0: Some(item_f0),
                dest_field0_1: None,
                container_elem_addr: None,
                deref_arg0: Some(deref_iter),
                closure_arg_ret: None,
                args: smallvec![Some(iter_ref)],
                mut_ref_args: smallvec![true],
                fresh_heap: 96,
                fresh_ptr: None,
            },
            &mut cs,
        );

        let res = Solver::new(arena.loc_count()).solve(&cs, &mut arena);
        assert!(res.points_to(item_f0).contains(&elem_obj));
    }

    #[test]
    fn sync_value_new_matches_semaphore_barrier_condvar_notify_and_emits_no_pointer() {
        assert!(is_sync_value_new_path("tokio::sync::Semaphore::new"));
        assert!(is_sync_value_new_path("tokio::sync::semaphore::Semaphore::const_new"));
        assert!(is_sync_value_new_path("std::sync::Barrier::new"));
        assert!(is_sync_value_new_path("std::sync::Condvar::new"));
        assert!(is_sync_value_new_path("tokio::sync::Notify::new"));
        assert!(!is_sync_value_new_path("std::sync::Mutex::new"));
        assert!(!is_sync_value_new_path("my_crate::Semaphore::new"));

        let mut cs = ConstraintSet::default();
        SyncValueNewModel.emit(
            &CallNodes {
                dest: 0,
                dest_field0: None,
                dest_field0_1: None,
                container_elem_addr: None,
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![None],
                mut_ref_args: smallvec![false],
                fresh_heap: 1,
                fresh_ptr: None,
            },
            &mut cs,
        );
        assert!(cs.is_empty());
    }

    #[test]
    fn map_models_preserve_indirection_entry_and_outer_mutex_isolation() {
        use crate::memory::pta::loc::{AllocSite, ProjElem};
        use crate::memory::pta::model::arc_rc::CloneModel;

        assert!(is_map_path("std::collections::hash::map::HashMap::insert"));
        assert!(is_map_path("alloc::collections::btree::map::BTreeMap::get"));
        assert!(is_collection_new_path(
            "std::collections::hash::map::HashMap::new",
            None
        ));
        assert!(is_collection_new_path(
            "core::default::Default::default",
            Some("std::collections::hash::map::HashMap<u32, i32>")
        ));
        assert!(is_slice_or_deque_get_ref_path("core::slice::<impl [T]>::get"));
        assert!(is_stdlib_iter_self_ty("hashbrown::map::Values<'_, u32, i32>"));
        assert!(is_vec_deque_path(
            "alloc::collections::vec_deque::VecDeque::push_back"
        ));
        assert!(!is_map_path("my_crate::HashMap::insert"));

        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let f0 = arena.extend_path(empty, ProjElem::Field(0));
        let idx = arena.extend_path(empty, ProjElem::Index);
        let ctx = Context::empty();

        let map_slot = arena.var_ctx(ctx.clone(), 0, 0, empty);
        let map_ref = arena.var_ctx(ctx.clone(), 0, 1, empty);
        let map_heap = arena.heap(AllocSite { func: 0, bb: 0, idx: 1 }, empty);
        let load_map = arena.var_ctx(ctx.clone(), 0, 10, empty);
        let elem_addr = arena.var_ctx(ctx.clone(), 0, 11, empty);

        let arc_orig = arena.var_ctx(ctx.clone(), 0, 2, empty);
        let arc_heap = arena.heap(AllocSite { func: 0, bb: 1, idx: 1 }, empty);
        let new_arc = arena.var_ctx(ctx.clone(), 0, 3, empty);
        let new_arc_heap = arena.heap(AllocSite { func: 0, bb: 2, idx: 1 }, empty);
        let entry_arc = arena.var_ctx(ctx.clone(), 0, 4, empty);
        let entry_arc_heap = arena.heap(AllocSite { func: 0, bb: 3, idx: 1 }, empty);
        let unrelated_heap = arena.heap(AllocSite { func: 0, bb: 4, idx: 1 }, empty);

        let opt_get = arena.var_ctx(ctx.clone(), 0, 5, empty);
        let opt_get_f0 = arena.var_ctx(ctx.clone(), 0, 5, f0);
        let cloned_arc = arena.var_ctx(ctx.clone(), 0, 6, empty);
        let opt_remove = arena.var_ctx(ctx.clone(), 0, 7, empty);
        let opt_remove_f0 = arena.var_ctx(ctx.clone(), 0, 7, f0);
        let entry_handle = arena.var_ctx(ctx.clone(), 0, 8, empty);
        let entry_handle_f0 = arena.var_ctx(ctx.clone(), 0, 8, f0);
        let entry_mut_ref = arena.var_ctx(ctx.clone(), 0, 9, empty);

        let mut cs = ConstraintSet::default();
        CollectionNewModel.emit(
            &CallNodes {
                dest: map_slot,
                dest_field0: None,
                dest_field0_1: None,
                container_elem_addr: None,
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![],
                mut_ref_args: smallvec![],
                fresh_heap: map_heap,
                fresh_ptr: None,
            },
            &mut cs,
        );
        cs.add(Constraint::AddressOf { dst: map_ref, obj: map_slot });
        cs.add(Constraint::Load { dst: load_map, src: map_ref });
        cs.add(Constraint::Offset { dst: elem_addr, src: load_map, suffix: idx });
        cs.add(Constraint::Offset { dst: elem_addr, src: map_ref, suffix: idx });
        cs.add(Constraint::AddressOf { dst: arc_orig, obj: arc_heap });
        cs.add(Constraint::AddressOf { dst: new_arc, obj: new_arc_heap });
        cs.add(Constraint::AddressOf { dst: entry_arc, obj: entry_arc_heap });

        MapInsertModel.emit(
            &CallNodes {
                dest: 99,
                dest_field0: None,
                dest_field0_1: None,
                container_elem_addr: Some(elem_addr),
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(map_ref), None, Some(arc_orig)],
                mut_ref_args: smallvec![true, false, false],
                fresh_heap: 98,
                fresh_ptr: None,
            },
            &mut cs,
        );
        MapGetRefModel.emit(
            &CallNodes {
                dest: opt_get,
                dest_field0: Some(opt_get_f0),
                dest_field0_1: None,
                container_elem_addr: Some(elem_addr),
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(map_ref), None],
                mut_ref_args: smallvec![false, false],
                fresh_heap: 97,
                fresh_ptr: None,
            },
            &mut cs,
        );
        CloneModel.emit(
            &CallNodes {
                dest: cloned_arc,
                dest_field0: None,
                dest_field0_1: None,
                container_elem_addr: None,
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(opt_get_f0)],
                mut_ref_args: smallvec![false],
                fresh_heap: 96,
                fresh_ptr: None,
            },
            &mut cs,
        );
        cs.add(Constraint::Store { dst: opt_get_f0, src: new_arc });
        MapEntryModel.emit(
            &CallNodes {
                dest: entry_handle,
                dest_field0: Some(entry_handle_f0),
                dest_field0_1: None,
                container_elem_addr: Some(elem_addr),
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(map_ref), None],
                mut_ref_args: smallvec![true, false],
                fresh_heap: 95,
                fresh_ptr: None,
            },
            &mut cs,
        );
        MapEntryOrInsertModel.emit(
            &CallNodes {
                dest: entry_mut_ref,
                dest_field0: None,
                dest_field0_1: None,
                container_elem_addr: None,
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(entry_handle), Some(entry_arc)],
                mut_ref_args: smallvec![false, false],
                fresh_heap: 94,
                fresh_ptr: None,
            },
            &mut cs,
        );
        MapRemoveModel.emit(
            &CallNodes {
                dest: opt_remove,
                dest_field0: Some(opt_remove_f0),
                dest_field0_1: None,
                container_elem_addr: Some(elem_addr),
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(map_ref), None],
                mut_ref_args: smallvec![true, false],
                fresh_heap: 93,
                fresh_ptr: None,
            },
            &mut cs,
        );

        // Moved map iteration (`let m2 = m; for v in m2.values()`):
        let moved_map = arena.var_ctx(ctx.clone(), 0, 12, empty);
        let moved_map_ref = arena.var_ctx(ctx.clone(), 0, 13, empty);
        let moved_load = arena.var_ctx(ctx.clone(), 0, 14, empty);
        let moved_elem_addr = arena.var_ctx(ctx.clone(), 0, 15, empty);
        let vals_iter = arena.var_ctx(ctx.clone(), 0, 16, empty);
        let vals_iter_ref = arena.var_ctx(ctx.clone(), 0, 17, empty);
        let vals_deref = arena.var_ctx(ctx.clone(), 0, 18, empty);
        let vals_next_f0 = arena.var_ctx(ctx.clone(), 0, 19, f0);
        cs.add(Constraint::Copy { dst: moved_map, src: map_slot });
        cs.add(Constraint::AddressOf { dst: moved_map_ref, obj: moved_map });
        cs.add(Constraint::Load { dst: moved_load, src: moved_map_ref });
        cs.add(Constraint::Offset { dst: moved_elem_addr, src: moved_load, suffix: idx });
        cs.add(Constraint::Offset { dst: moved_elem_addr, src: moved_map_ref, suffix: idx });
        ContainerIterCreateModel.emit(
            &CallNodes {
                dest: vals_iter,
                dest_field0: None,
                dest_field0_1: None,
                container_elem_addr: Some(moved_elem_addr),
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(moved_map_ref)],
                mut_ref_args: smallvec![false],
                fresh_heap: 92,
                fresh_ptr: None,
            },
            &mut cs,
        );
        cs.add(Constraint::AddressOf { dst: vals_iter_ref, obj: vals_iter });
        cs.add(Constraint::Load { dst: vals_deref, src: vals_iter_ref });
        StdIteratorNextModel.emit(
            &CallNodes {
                dest: 91,
                dest_field0: Some(vals_next_f0),
                dest_field0_1: None,
                container_elem_addr: None,
                deref_arg0: Some(vals_deref),
                closure_arg_ret: None,
                args: smallvec![Some(vals_iter_ref)],
                mut_ref_args: smallvec![true],
                fresh_heap: 90,
                fresh_ptr: None,
            },
            &mut cs,
        );

        let res = Solver::new(arena.loc_count()).solve(&cs, &mut arena);
        assert!(res.points_to(cloned_arc).contains(&arc_heap));
        assert!(res.points_to(opt_remove_f0).contains(&arc_heap));
        assert!(res.points_to(opt_remove_f0).contains(&new_arc_heap));
        assert!(res.points_to(opt_remove_f0).contains(&entry_arc_heap));
        assert!(!res.points_to(opt_remove_f0).contains(&unrelated_heap));
        // Moved-map `.values()` iteration still yields `arc_heap`:
        assert!(res.points_to(vals_next_f0).contains(&arc_heap));
        // `entry().or_insert(entry_arc)` must NOT corrupt `arc_heap` or create self-loop on `entry_arc_heap`:
        assert!(!res.points_to(arc_heap).contains(&entry_arc_heap));
        assert!(!res.points_to(entry_arc_heap).contains(&entry_arc_heap));

        // `Arc<Mutex<HashMap<K, Arc<Mutex<V>>>>>` outer-vs-inner lock isolation for BOTH `.get()` AND `.values()`:
        let outer_mu = arena.heap(AllocSite { func: 0, bb: 5, idx: 1 }, empty);
        let guard_deref = arena.var_ctx(ctx.clone(), 0, 20, empty);
        let outer_load = arena.var_ctx(ctx.clone(), 0, 21, empty);
        let outer_elem = arena.var_ctx(ctx.clone(), 0, 22, empty);
        let inner_opt_f0 = arena.var_ctx(ctx.clone(), 0, 23, f0);
        let inner_deref = arena.var_ctx(ctx.clone(), 0, 24, empty);
        let g_vals_iter = arena.var_ctx(ctx.clone(), 0, 25, empty);
        let g_vals_iter_ref = arena.var_ctx(ctx.clone(), 0, 26, empty);
        let g_vals_deref = arena.var_ctx(ctx.clone(), 0, 27, empty);
        let g_vals_item_f0 = arena.var_ctx(ctx, 0, 28, f0);
        let mut cs2 = ConstraintSet::default();
        cs2.add(Constraint::AddressOf { dst: guard_deref, obj: outer_mu });
        cs2.add(Constraint::AddressOf { dst: outer_mu, obj: map_heap });
        cs2.add(Constraint::AddressOf { dst: arc_orig, obj: arc_heap });
        cs2.add(Constraint::Load { dst: outer_load, src: guard_deref });
        cs2.add(Constraint::Offset { dst: outer_elem, src: outer_load, suffix: idx });
        cs2.add(Constraint::Offset { dst: outer_elem, src: guard_deref, suffix: idx });
        MapInsertModel.emit(
            &CallNodes {
                dest: 89,
                dest_field0: None,
                dest_field0_1: None,
                container_elem_addr: Some(outer_elem),
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(guard_deref), None, Some(arc_orig)],
                mut_ref_args: smallvec![true, false, false],
                fresh_heap: 88,
                fresh_ptr: None,
            },
            &mut cs2,
        );
        MapGetRefModel.emit(
            &CallNodes {
                dest: 87,
                dest_field0: Some(inner_opt_f0),
                dest_field0_1: None,
                container_elem_addr: Some(outer_elem),
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(guard_deref), None],
                mut_ref_args: smallvec![false, false],
                fresh_heap: 86,
                fresh_ptr: None,
            },
            &mut cs2,
        );
        CloneModel.emit(
            &CallNodes {
                dest: inner_deref,
                dest_field0: None,
                dest_field0_1: None,
                container_elem_addr: None,
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(inner_opt_f0)],
                mut_ref_args: smallvec![false],
                fresh_heap: 85,
                fresh_ptr: None,
            },
            &mut cs2,
        );
        ContainerIterCreateModel.emit(
            &CallNodes {
                dest: g_vals_iter,
                dest_field0: None,
                dest_field0_1: None,
                container_elem_addr: Some(outer_elem),
                deref_arg0: None,
                closure_arg_ret: None,
                args: smallvec![Some(guard_deref)],
                mut_ref_args: smallvec![false],
                fresh_heap: 84,
                fresh_ptr: None,
            },
            &mut cs2,
        );
        cs2.add(Constraint::AddressOf { dst: g_vals_iter_ref, obj: g_vals_iter });
        cs2.add(Constraint::Load { dst: g_vals_deref, src: g_vals_iter_ref });
        StdIteratorNextModel.emit(
            &CallNodes {
                dest: 83,
                dest_field0: Some(g_vals_item_f0),
                dest_field0_1: None,
                container_elem_addr: None,
                deref_arg0: Some(g_vals_deref),
                closure_arg_ret: None,
                args: smallvec![Some(g_vals_iter_ref)],
                mut_ref_args: smallvec![true],
                fresh_heap: 82,
                fresh_ptr: None,
            },
            &mut cs2,
        );
        let res2 = Solver::new(arena.loc_count()).solve(&cs2, &mut arena);
        assert!(res2.points_to(inner_deref).contains(&arc_heap));
        assert!(!res2.points_to(inner_deref).contains(&outer_mu));
        assert!(!res2.points_to(outer_mu).contains(&arc_heap));
        assert!(res2.points_to(g_vals_item_f0).contains(&arc_heap));
        assert!(!res2.points_to(g_vals_item_f0).contains(&outer_mu));
    }

    #[test]
    fn into_iter_splits_collections_from_existing_iterators() {
        let into_iter = "core::iter::traits::collect::IntoIterator::into_iter";
        assert!(is_container_iter_create_path(
            into_iter,
            Some("&alloc::vec::Vec<i32>")
        ));
        assert!(is_container_iter_create_path(
            into_iter,
            Some("&'a mut std::collections::hash::map::HashMap<u32, i32>")
        ));
        assert!(is_container_iter_create_path(
            into_iter,
            Some("[std::sync::Arc<i32>; 4]")
        ));
        assert!(!is_transparent_wrapper_copy_path(
            into_iter,
            Some("&alloc::vec::Vec<i32>")
        ));

        // Existing iterators (as desugared by `for v in map.values()` / `for x in vec.iter()`)
        // must hit identity `TransparentWrapperCopyModel`, NOT append a second `[Index]`.
        let values_iter = "std::collections::hash::map::Values<'_, u32, i32>";
        let slice_iter = "core::slice::iter::Iter<'_, i32>";
        assert!(!is_container_iter_create_path(into_iter, Some(values_iter)));
        assert!(is_transparent_wrapper_copy_path(into_iter, Some(values_iter)));
        assert!(!is_container_iter_create_path(into_iter, Some(slice_iter)));
        assert!(is_transparent_wrapper_copy_path(into_iter, Some(slice_iter)));
    }
}
