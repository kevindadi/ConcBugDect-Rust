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

use super::{CallModel, CallNodes};
use crate::memory::pta::constraint::{Constraint, ConstraintSet};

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

fn is_stdlib_iter_self_ty(self_ty: &str) -> bool {
    let trimmed = self_ty
        .strip_prefix("&mut ")
        .or_else(|| self_ty.strip_prefix('&'))
        .unwrap_or(self_ty);
    trimmed.starts_with("core::")
        || trimmed.starts_with("std::")
        || trimmed.starts_with("alloc::")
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
    if (path.starts_with("core::slice::") || path.starts_with("std::slice::"))
        && matches!(method, "iter" | "iter_mut")
    {
        return true;
    }
    if (path.starts_with("core::iter::traits::collect::IntoIterator")
        || path.starts_with("std::iter::IntoIterator"))
        && method == "into_iter"
    {
        return first_subst_ty.is_some_and(is_stdlib_iter_self_ty);
    }
    if is_known_deref_trait_path(path)
        && first_subst_ty.is_some_and(|t| t.contains("ManuallyDrop<"))
    {
        return true;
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

fn is_container_iter_path(path: &str, first_subst_ty: Option<&str>) -> bool {
    let method = method_of(path);
    if is_vec_path(path) && matches!(method, "get" | "get_mut" | "first" | "last" | "pop") {
        return true;
    }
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

/// `Vec::push(&mut self, value)`.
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
        n_args == 2 && is_vec_path(&path) && method_of(&path) == "push"
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let (Some(Some(vec)), Some(Some(val))) =
            (nodes.args.first().copied(), nodes.args.get(1).copied())
        {
            out.add(Constraint::Store {
                dst: vec,
                src: val,
            });
        }
    }
}

/// `Vec::{get, get_mut, first, last, pop}`, stdlib `Iterator::next`, and
/// `slice::iter::Iter::next`.
pub struct ContainerIterModel;

impl CallModel for ContainerIterModel {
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
        is_container_iter_path(&tcx.def_path_str(def_id), first_ty.as_deref())
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(Some(container)) = nodes.args.first().copied() {
            out.add(Constraint::Copy {
                dst: nodes.dest,
                src: container,
            });
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: container,
            });
        }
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
        assert!(is_transparent_wrapper_copy_path("std::slice::iter", None));
        assert!(is_transparent_wrapper_copy_path(
            "core::iter::traits::collect::IntoIterator::into_iter",
            Some("&alloc::vec::Vec<i32>")
        ));
        assert!(!is_transparent_wrapper_copy_path(
            "core::iter::traits::collect::IntoIterator::into_iter",
            Some("my_crate::MyContainer")
        ));

        let mut copy_cs = ConstraintSet::default();
        TransparentWrapperCopyModel.emit(
            &CallNodes {
                dest: 0,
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
        assert!(is_container_iter_path("alloc::vec::Vec::get", None));
        assert!(is_container_iter_path(
            "core::iter::traits::iterator::Iterator::next",
            Some("core::slice::iter::Iter<'_, i32>")
        ));
        assert!(!is_container_iter_path(
            "core::iter::traits::iterator::Iterator::next",
            Some("my_crate::MyIter")
        ));
        assert!(!is_container_iter_path("std::slice::iter", None));

        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let ctx = Context::empty();
        let vec_ref = arena.var_ctx(ctx.clone(), 0, 0, empty);
        let vec_obj = arena.var_ctx(ctx.clone(), 0, 1, empty);
        let elem = arena.var_ctx(ctx.clone(), 0, 2, empty);
        let elem_obj = arena.var_ctx(ctx.clone(), 0, 3, empty);
        let iter = arena.var_ctx(ctx.clone(), 0, 4, empty);
        let item = arena.var_ctx(ctx, 0, 5, empty);

        let mut cs = ConstraintSet::default();
        cs.add(Constraint::AddressOf { dst: vec_ref, obj: vec_obj });
        cs.add(Constraint::AddressOf { dst: elem, obj: elem_obj });

        VecPushModel.emit(
            &CallNodes {
                dest: 99,
                args: smallvec![Some(vec_ref), Some(elem)],
                mut_ref_args: smallvec![true, false],
                fresh_heap: 98,
                fresh_ptr: None,
            },
            &mut cs,
        );
        TransparentWrapperCopyModel.emit(
            &CallNodes {
                dest: iter,
                args: smallvec![Some(vec_ref)],
                mut_ref_args: smallvec![false],
                fresh_heap: 97,
                fresh_ptr: None,
            },
            &mut cs,
        );
        ContainerIterModel.emit(
            &CallNodes {
                dest: item,
                args: smallvec![Some(iter)],
                mut_ref_args: smallvec![true],
                fresh_heap: 96,
                fresh_ptr: None,
            },
            &mut cs,
        );

        let res = Solver::new(arena.loc_count()).solve(&cs, &mut arena);
        assert!(res.points_to(item).contains(&elem_obj));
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
                args: smallvec![None],
                mut_ref_args: smallvec![false],
                fresh_heap: 1,
                fresh_ptr: None,
            },
            &mut cs,
        );
        assert!(cs.is_empty());
    }
}
