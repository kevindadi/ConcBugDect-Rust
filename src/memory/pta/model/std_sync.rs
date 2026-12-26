//! Standard-library and synchronization-primitive call-semantics models.
//!
//! # Architecture & Indirection Invariants
//!
//! Because `CrateExpansionPolicy::allows_def_for_cir` keeps standard-library
//! (`core`/`alloc`/`std`) and third-party sync crate MIR unexpanded, these
//! models define the pointer-flow semantics of synchronization containers,
//! interior-mutability cells, channels, join handles, collections, and
//! iterators:
//!
//! - **Uniform 2-hop container invariant**: `Mutex`, `RwLock`, `RefCell`,
//!   `Cell`, `UnsafeCell`, `OnceLock`, `OnceCell`, `LazyLock`, and `LazyCell`
//!   all place the container variable at hop 1 (`pts(V_cell) = { H_cell }`)
//!   and the stored inner value `T` inside `H_cell` (`pts(H_cell)` /
//!   `H_cell.field`). `builder.rs` maintains this exact same 2-hop invariant
//!   for CTFE `static`/`const` containers via deterministic synthetic inner
//!   globals (`Global(key) -> Global(key | INNER_TAG)`), so every cell model
//!   uniformly peels `&self` via `deref_arg0` (`Load(arg0) -> { H_cell }`).
//! - **Outermost `Self`-type anchoring**: All `Deref`/`DerefMut`/`IntoIterator`
//!   trait matchers inspect the peeled *outermost* type head (`outer_type_head`
//!   / `CallSig::first_subst_outer_adt_path`) so wrappers such as
//!   `MutexGuard<Vec<T>>`, `Box<Vec<T>>`, `Pin<&mut Vec<T>>`, or
//!   `UserWrapper<Vec<T>>` are never hijacked by nested type arguments.
//! - **Separated indirection tiers**:
//!   - [`TransparentWrapperCopyModel`]: zero-deref wrappers (`Copy` only).
//!   - [`PointerRefDerefModel`]: single-deref pointer/box/pin/vec/cell/watch-ref
//!     accessors (`Load` only).
//!   - [`SyncGuardMapModel`]: guard/ref projection combinators (`::map`,
//!     `::try_map`, `::filter_map`) propagating callback returns with field
//!     precision.
//!   - [`SyncLockAndDerefModel`]: lock acquisitions and lock/lazy guard derefs
//!     (`Copy + Load`).
//! - **Isolated swap scratchpads**: [`CellSwapModel`] and [`RefCellSwapModel`]
//!   use dedicated fresh per-call `swap_temps` (`[heap_b, val_a, val_b]`) rather
//!   than `nodes.dest` (`_0: ()`) so unrelated `swap()` calls never cross-contaminate.
//! - **Declarative aggregate field propagation**: Value-storing, value-loading,
//!   and swapping models declare [`AggregateSpec`] so composite values `T`
//!   preserve every field prefix through containers, cells, channels, and join handles.

use smallvec::SmallVec;

use super::{
    AggregateLoadDst, AggregateSlot, AggregateSpec, AggregateStoreSrc, CallModel, CallNodes,
    CallSig,
};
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

/// Strip all leading `&` / `&'a` / `&mut` reference prefixes from a formatted type string.
fn strip_ref_prefix(ty: &str) -> &str {
    let mut s = ty.trim_start();
    loop {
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
        } else {
            break;
        }
    }
    s
}

/// Extract the outermost concrete type path from a formatted Rust type string
/// by peeling outer reference prefixes and discarding any `<...>` generic
/// argument list. Prevents substring matches against inner generic arguments
/// (e.g. `MutexGuard<'_, Vec<T>>` yields `"std::sync::MutexGuard"`, never `Vec`).
#[inline]
fn outer_type_head(ty: &str) -> &str {
    let s = strip_ref_prefix(ty);
    s.split('<').next().unwrap_or(s).trim()
}

#[inline]
fn is_manually_drop_self_ty(self_ty: &str) -> bool {
    matches!(
        outer_type_head(self_ty),
        "core::mem::manually_drop::ManuallyDrop"
            | "std::mem::ManuallyDrop"
            | "core::mem::ManuallyDrop"
    )
}

#[inline]
fn is_pointer_ref_deref_self_ty(self_ty: &str) -> bool {
    matches!(
        outer_type_head(self_ty),
        "core::pin::Pin"
            | "std::pin::Pin"
            | "alloc::boxed::Box"
            | "std::boxed::Box"
            | "alloc::vec::Vec"
            | "std::vec::Vec"
            | "tokio::sync::watch::Ref"
    )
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
        if matches!(
            path,
            "core::pin::pin_new_unchecked_in_helper" | "std::pin::pin_new_unchecked_in_helper"
        ) {
            return true;
        }
        if is_non_null_path(path) && matches!(method, "new" | "new_unchecked" | "as_ptr") {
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
        && first_subst_ty.is_some_and(is_manually_drop_self_ty)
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
        // `UnsafeCell` and `Cell` are 2-hop containers (`pts(V_cell) = { H_cell }`,
        // `pts(H_cell) = inner value`):
        // - `get`/`get_mut`/`as_ptr` take `&self`/`&mut self` (`pts(arg0) = { V_cell }`)
        //   and return `*mut T`/`&mut T` (`pts(dest) = { H_cell }`), which is 1 `Load`.
        // - `into_inner` takes `self` by value (`pts(arg0) = { H_cell }`) and returns
        //   `T` by value (`pts(dest) = pts(H_cell)`), which is also 1 `Load` (plus
        //   aggregate field loading when `T` is composite).
        if is_unsafe_cell(path) && matches!(method, "get" | "get_mut" | "into_inner") {
            return true;
        }
        if is_plain_cell(path) && matches!(method, "as_ptr" | "get_mut" | "into_inner") {
            return true;
        }
        if path.starts_with("tokio::sync::watch::Ref::") && method == "deref" {
            return true;
        }
    }
    if is_box_path(path) && matches!(method, "deref" | "deref_mut") {
        return true;
    }
    if is_vec_path(path) && matches!(method, "deref" | "deref_mut") {
        return true;
    }
    if is_known_deref_trait_path(path)
        && first_subst_ty.is_some_and(is_pointer_ref_deref_self_ty)
    {
        return true;
    }
    false
}

fn is_sync_guard_map_path(path: &str) -> bool {
    if !is_sync_crate_prefix(path) {
        return false;
    }
    let method = method_of(path);
    if !matches!(method, "map" | "try_map" | "filter_map") {
        return false;
    }
    path.contains("MutexGuard")
        || path.contains("RwLockReadGuard")
        || path.contains("RwLockWriteGuard")
        || path.contains("MappedMutexGuard")
        || path.contains("MappedRwLockReadGuard")
        || path.contains("MappedRwLockWriteGuard")
        || ((path.starts_with("core::cell::Ref") || path.starts_with("std::cell::Ref"))
            && !is_ref_cell(path))
}

fn is_sync_lock_deref_self_ty(self_ty: &str) -> bool {
    let head = outer_type_head(self_ty);
    if !(is_sync_crate_prefix(head) || head.starts_with("once_cell::")) {
        return false;
    }
    let name = method_of(head);
    match name {
        "MutexGuard"
        | "RwLockReadGuard"
        | "RwLockWriteGuard"
        | "MappedMutexGuard"
        | "MappedRwLockReadGuard"
        | "MappedRwLockWriteGuard"
        | "OwnedMutexGuard"
        | "OwnedRwLockReadGuard"
        | "OwnedRwLockWriteGuard"
        | "OwnedMappedMutexGuard"
        | "OwnedMappedRwLockReadGuard"
        | "OwnedMappedRwLockWriteGuard"
        | "LazyLock"
        | "LazyCell"
        | "Lazy" => true,
        "Ref" | "RefMut" => {
            head.starts_with("core::cell::") || head.starts_with("std::cell::")
        }
        _ => false,
    }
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
            && matches!(method, "deref" | "deref_mut")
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
            && matches!(method, "deref" | "deref_mut")
        {
            return true;
        }
        if (path.contains("OnceLock")
            || path.contains("LazyLock")
            || path.contains("LazyCell")
            || path.contains("once_cell::"))
            && matches!(method, "deref" | "get" | "force")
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

/// `alloc::boxed::box_new_uninit` / `box_new_zeroed` / `Box::new_uninit` (used by `vec![...]`).
/// Points both `dest` and `dest.0` (`BoxRaw`) at `fresh_heap` so `BoxDerefTransmute`
/// of `box.0` resolves directly to the backing array heap.
pub struct BoxNewUninitModel;

impl CallModel for BoxNewUninitModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        (sig.path.starts_with("alloc::boxed::") || sig.path.starts_with("std::boxed::"))
            && matches!(
                method_of(sig.path),
                "box_new_uninit" | "box_new_zeroed" | "new_uninit" | "new_zeroed"
            )
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        out.add(Constraint::AddressOf {
            dst: nodes.dest,
            obj: nodes.fresh_heap,
        });
        if let Some(f0) = nodes.dest_field0 {
            out.add(Constraint::AddressOf {
                dst: f0,
                obj: nodes.fresh_heap,
            });
        }
    }

    fn needs_dest_fields(&self) -> bool {
        true
    }
}

/// `alloc::boxed::box_assume_init_into_vec_unsafe` / `alloc::slice::into_vec`:
/// preserves the backing heap allocated by `BoxNewUninitModel` / `Box::new` into the `Vec`.
pub struct SliceIntoVecModel;

impl CallModel for SliceIntoVecModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args >= 1
            && ((sig.path.starts_with("alloc::boxed::") || sig.path.starts_with("std::boxed::"))
                && matches!(
                    method_of(sig.path),
                    "box_assume_init_into_vec_unsafe" | "into_vec"
                )
                || (sig.path.starts_with("alloc::slice::") || sig.path.starts_with("std::slice::"))
                    && method_of(sig.path) == "into_vec")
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

fn is_spawn_handle_path(path: &str) -> bool {
    let method = method_of(path);
    (path.starts_with("std::thread::") || path.starts_with("tokio::"))
        && matches!(method, "spawn" | "spawn_local" | "spawn_blocking")
}

/// `std::thread::spawn`, `std::thread::Builder::spawn`, `std::thread::Scope::spawn`,
/// `tokio::task::{spawn, spawn_local, spawn_blocking}`, and `tokio::runtime::*::spawn`:
/// allocates a dedicated `JoinHandle` heap and stores the spawned closure/coroutine's
/// return value (`closure_arg_ret` and `closure_arg_ret_f0` for `Poll::Ready(T)`) inside it.
pub struct SpawnHandleModel;

impl CallModel for SpawnHandleModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args >= 1 && is_spawn_handle_path(sig.path)
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        out.add(Constraint::AddressOf {
            dst: nodes.dest,
            obj: nodes.fresh_heap,
        });
        if let Some(f0) = nodes.dest_field0 {
            out.add(Constraint::AddressOf {
                dst: f0,
                obj: nodes.fresh_heap,
            });
        }
        if let Some(clo_ret) = nodes.closure_arg_ret {
            out.add(Constraint::Store {
                dst: nodes.dest,
                src: clo_ret,
            });
        }
        if let Some(clo_f0) = nodes.closure_arg_ret_f0 {
            out.add(Constraint::Store {
                dst: nodes.dest,
                src: clo_f0,
            });
        }
    }

    fn needs_dest_fields(&self) -> bool {
        true
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            store: Some((AggregateSlot::Dest, AggregateStoreSrc::ClosureRet)),
            ..AggregateSpec::default()
        }
    }
}

/// `std::thread::{JoinHandle, ScopedJoinHandle}::join(self) -> thread::Result<T>`:
/// loads the thread closure's return value stored in the `JoinHandle` heap into
/// `dest` and `Result::Ok` payload `dest.0`.
pub struct JoinHandleJoinModel;

impl CallModel for JoinHandleJoinModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 1
            && sig.path.starts_with("std::thread::")
            && (sig.path.contains("JoinHandle::") || sig.path.contains("ScopedJoinHandle::"))
            && method_of(sig.path) == "join"
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(Some(handle)) = nodes.args.first().copied() {
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: handle,
            });
            if let Some(f0) = nodes.dest_field0 {
                out.add(Constraint::Load {
                    dst: f0,
                    src: handle,
                });
            }
        }
    }

    fn needs_dest_fields(&self) -> bool {
        true
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            load: Some((AggregateSlot::Arg0, AggregateLoadDst::DestField0)),
            ..AggregateSpec::default()
        }
    }
}

fn is_channel_crate_prefix(path: &str) -> bool {
    path.starts_with("std::sync::mpsc::")
        || path.starts_with("tokio::sync::mpsc::")
        || path.starts_with("tokio::sync::oneshot::")
        || path.starts_with("tokio::sync::broadcast::")
        || path.starts_with("tokio::sync::watch::")
        || path.starts_with("crossbeam_channel::")
}

/// `tokio::sync::watch::channel(init)`: allocates a shared channel heap `H_chan`,
/// binds both `dest.0` (`Sender`) and `dest.1` (`Receiver`) to `H_chan`, and
/// stores the initial value `args[0]` into `H_chan[*]` via `fresh_heap_elem_addr`
/// (plus composite fields via `AggregateSpec`).
pub struct WatchChannelCreateModel;

impl CallModel for WatchChannelCreateModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args >= 1
            && sig.path.starts_with("tokio::sync::watch::")
            && method_of(sig.path) == "channel"
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        out.add(Constraint::AddressOf {
            dst: nodes.dest,
            obj: nodes.fresh_heap,
        });
        if let Some(f0) = nodes.dest_field0 {
            out.add(Constraint::AddressOf {
                dst: f0,
                obj: nodes.fresh_heap,
            });
        }
        if let Some(f1) = nodes.dest_field1 {
            out.add(Constraint::AddressOf {
                dst: f1,
                obj: nodes.fresh_heap,
            });
        }
        if let (Some(elem_addr), Some(Some(init_val))) =
            (nodes.fresh_heap_elem_addr, nodes.args.first().copied())
        {
            out.add(Constraint::Store {
                dst: elem_addr,
                src: init_val,
            });
        }
    }

    fn needs_dest_fields(&self) -> bool {
        true
    }

    fn needs_fresh_heap_elem_addr(&self) -> bool {
        true
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            store: Some((AggregateSlot::FreshHeapElem, AggregateStoreSrc::Arg(0))),
            ..AggregateSpec::default()
        }
    }
}

/// Channel constructors (`mpsc::channel`, `sync_channel`, `unbounded_channel`,
/// `oneshot::channel`, `broadcast::channel`, `crossbeam_channel::{bounded, unbounded}`):
/// allocate one shared channel heap `H_chan` and bind both tuple elements `dest.0`
/// (`Sender`) and `dest.1` (`Receiver`) to `H_chan`, keeping distinct channels disjoint.
pub struct ChannelCreateModel;

impl CallModel for ChannelCreateModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        is_channel_crate_prefix(sig.path)
            && !sig.path.starts_with("tokio::sync::watch::")
            && matches!(
                method_of(sig.path),
                "channel" | "sync_channel" | "unbounded_channel" | "bounded" | "unbounded"
            )
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        out.add(Constraint::AddressOf {
            dst: nodes.dest,
            obj: nodes.fresh_heap,
        });
        if let Some(f0) = nodes.dest_field0 {
            out.add(Constraint::AddressOf {
                dst: f0,
                obj: nodes.fresh_heap,
            });
        }
        if let Some(f1) = nodes.dest_field1 {
            out.add(Constraint::AddressOf {
                dst: f1,
                obj: nodes.fresh_heap,
            });
        }
    }

    fn needs_dest_fields(&self) -> bool {
        true
    }
}

/// Channel send methods (`Sender::{send, try_send, blocking_send, send_replace}`,
/// `SyncSender::{send, try_send}`, `UnboundedSender::send`): store sent values
/// into the channel's indexed buffer slot `H_chan[*]`.
pub struct ChannelSendModel;

impl CallModel for ChannelSendModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args >= 2
            && is_channel_crate_prefix(sig.path)
            && sig.path.contains("Sender::")
            && matches!(
                method_of(sig.path),
                "send" | "try_send" | "blocking_send" | "send_replace"
            )
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        let slot = nodes
            .container_elem_addr
            .or_else(|| nodes.args.first().copied().flatten());
        if let (Some(elem_addr), Some(Some(val))) = (slot, nodes.args.get(1).copied()) {
            out.add(Constraint::Store {
                dst: elem_addr,
                src: val,
            });
        }
    }

    fn needs_container_elem_addr(&self) -> bool {
        true
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            store: Some((AggregateSlot::ContainerElem, AggregateStoreSrc::Arg(1))),
            ..AggregateSpec::default()
        }
    }
}

/// `tokio::sync::watch::Receiver::{borrow, borrow_and_update}(&self) -> watch::Ref<'_, T>`:
/// returns a guard pointing to `H_chan[*]` so `<watch::Ref<T> as Deref>::deref`
/// (`PointerRefDerefModel`) yields `&T` with exact indirection for pointers,
/// `Arc::clone`, and composite struct field access.
pub struct WatchRecvBorrowModel;

impl CallModel for WatchRecvBorrowModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 1
            && sig.path.starts_with("tokio::sync::watch::")
            && sig.path.contains("Receiver::")
            && matches!(method_of(sig.path), "borrow" | "borrow_and_update")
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

/// Synchronous channel receive methods (`std::sync::mpsc::Receiver::{recv, try_recv, recv_timeout}`,
/// `crossbeam_channel::Receiver::{recv, try_recv, recv_timeout}`,
/// `tokio::sync::*::{try_recv, blocking_recv}`): load by-value items from `H_chan[*]`
/// into `dest` and `dest.0` (`Result::Ok` / `Option::Some`).
pub struct ChannelRecvSyncModel;

impl CallModel for ChannelRecvSyncModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        if sig.n_args < 1 || !is_channel_crate_prefix(sig.path) || !sig.path.contains("Receiver::")
        {
            return false;
        }
        let method = method_of(sig.path);
        if sig.path.starts_with("tokio::sync::") {
            matches!(method, "try_recv" | "blocking_recv")
        } else {
            matches!(method, "recv" | "try_recv" | "recv_timeout" | "recv_deadline")
        }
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

    fn needs_dest_fields(&self) -> bool {
        true
    }

    fn needs_container_elem_addr(&self) -> bool {
        true
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            load: Some((AggregateSlot::ContainerElem, AggregateLoadDst::DestField0)),
            ..AggregateSpec::default()
        }
    }
}

/// Async channel receive future constructors (`tokio::sync::{mpsc, broadcast}::*::Receiver::recv`):
/// return a future holding the channel's indexed element slot `H_chan[*]` so
/// `Future::poll` loads sent items into `Poll::Ready(Option/Result(T))`.
pub struct ChannelRecvAsyncModel;

impl CallModel for ChannelRecvAsyncModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 1
            && (sig.path.starts_with("tokio::sync::mpsc::")
                || sig.path.starts_with("tokio::sync::broadcast::"))
            && sig.path.contains("Receiver::")
            && method_of(sig.path) == "recv"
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

fn is_once_cell_or_lock_path(path: &str) -> bool {
    (is_sync_crate_prefix(path) || path.starts_with("once_cell::"))
        && (path.contains("OnceLock::") || path.contains("OnceCell::"))
}

fn is_lazy_lock_or_cell_path(path: &str) -> bool {
    (is_sync_crate_prefix(path) || path.starts_with("once_cell::"))
        && (path.contains("LazyLock::")
            || path.contains("LazyCell::")
            || path.contains("once_cell::sync::Lazy::")
            || path.contains("once_cell::unsync::Lazy::"))
}

/// `OnceLock::new` / `OnceCell::new` / `tokio::sync::OnceCell::{new, const_new}`:
/// allocates a dedicated cell heap `H_once`.
pub struct OnceLockNewModel;

impl CallModel for OnceLockNewModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        is_once_cell_or_lock_path(sig.path) && matches!(method_of(sig.path), "new" | "const_new")
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        out.add(Constraint::AddressOf {
            dst: nodes.dest,
            obj: nodes.fresh_heap,
        });
    }
}

/// `OnceLock::set(&self, val)` / `OnceCell::set(&self, val)`.
pub struct OnceLockSetModel;

impl CallModel for OnceLockSetModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 2 && is_once_cell_or_lock_path(sig.path) && method_of(sig.path) == "set"
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let (Some(cell_heap), Some(Some(val))) =
            (nodes.deref_arg0, nodes.args.get(1).copied())
        {
            out.add(Constraint::Store {
                dst: cell_heap,
                src: val,
            });
        }
    }

    fn needs_deref_arg0(&self) -> bool {
        true
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            store: Some((AggregateSlot::DerefArg0, AggregateStoreSrc::Arg(1))),
            ..AggregateSpec::default()
        }
    }
}

/// `OnceLock::get(&self) -> Option<&T>` / `OnceCell::get(&self) -> Option<&T>`:
/// returns a reference pointing to `H_once` in both `dest` and `dest.0`.
pub struct OnceLockGetModel;

impl CallModel for OnceLockGetModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 1
            && is_once_cell_or_lock_path(sig.path)
            && matches!(method_of(sig.path), "get" | "get_mut")
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(cell_heap) = nodes.deref_arg0 {
            out.add(Constraint::Copy {
                dst: nodes.dest,
                src: cell_heap,
            });
            if let Some(f0) = nodes.dest_field0 {
                out.add(Constraint::Copy {
                    dst: f0,
                    src: cell_heap,
                });
            }
        }
    }

    fn needs_dest_fields(&self) -> bool {
        true
    }

    fn needs_deref_arg0(&self) -> bool {
        true
    }
}

/// `OnceLock::{get_or_init, get_or_try_init}(&self, f)` / `OnceCell::{get_or_init, get_or_try_init}`:
/// stores the initializer closure/coroutine's return value into `H_once` and returns
/// `&T` (`dest` and `dest.0`) pointing to `H_once`.
pub struct OnceLockGetOrInitModel;

impl CallModel for OnceLockGetOrInitModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 2
            && is_once_cell_or_lock_path(sig.path)
            && matches!(method_of(sig.path), "get_or_init" | "get_or_try_init")
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        let Some(cell_heap) = nodes.deref_arg0 else {
            return;
        };
        if let Some(clo_ret) = nodes.closure_arg_ret {
            out.add(Constraint::Store {
                dst: cell_heap,
                src: clo_ret,
            });
        }
        if let Some(clo_f0) = nodes.closure_arg_ret_f0 {
            out.add(Constraint::Store {
                dst: cell_heap,
                src: clo_f0,
            });
        }
        out.add(Constraint::Copy {
            dst: nodes.dest,
            src: cell_heap,
        });
        if let Some(f0) = nodes.dest_field0 {
            out.add(Constraint::Copy {
                dst: f0,
                src: cell_heap,
            });
        }
    }

    fn needs_dest_fields(&self) -> bool {
        true
    }

    fn needs_deref_arg0(&self) -> bool {
        true
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            store: Some((AggregateSlot::DerefArg0, AggregateStoreSrc::ClosureRet)),
            ..AggregateSpec::default()
        }
    }
}

/// `LazyLock::new(f)` / `LazyCell::new(f)` / `once_cell::sync::Lazy::new(f)`:
/// allocates a lazy cell heap and stores the initializer closure's return value inside it.
pub struct LazyNewModel;

impl CallModel for LazyNewModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 1 && is_lazy_lock_or_cell_path(sig.path) && method_of(sig.path) == "new"
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        out.add(Constraint::AddressOf {
            dst: nodes.dest,
            obj: nodes.fresh_heap,
        });
        if let Some(clo_ret) = nodes.closure_arg_ret {
            out.add(Constraint::Store {
                dst: nodes.dest,
                src: clo_ret,
            });
        }
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            store: Some((AggregateSlot::Dest, AggregateStoreSrc::ClosureRet)),
            ..AggregateSpec::default()
        }
    }
}

/// `RefCell::replace(&self, val) -> T` / `RefCell::replace_with(&self, f) -> T`:
/// writes `val` (or `closure_arg_ret`) into the `RefCell`'s inner heap (`deref_arg0`)
/// and loads the previous inner value into `dest`.
pub struct RefCellReplaceModel;

impl CallModel for RefCellReplaceModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 2
            && is_ref_cell(sig.path)
            && matches!(method_of(sig.path), "replace" | "replace_with")
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        let Some(cell_heap) = nodes.deref_arg0 else {
            return;
        };
        out.add(Constraint::Load {
            dst: nodes.dest,
            src: cell_heap,
        });
        if let Some(clo_ret) = nodes.closure_arg_ret {
            out.add(Constraint::Store {
                dst: cell_heap,
                src: clo_ret,
            });
        } else if let Some(Some(val)) = nodes.args.get(1).copied() {
            out.add(Constraint::Store {
                dst: cell_heap,
                src: val,
            });
        }
    }

    fn needs_deref_arg0(&self) -> bool {
        true
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            store: Some((AggregateSlot::DerefArg0, AggregateStoreSrc::ClosureRetOrArg(1))),
            load: Some((AggregateSlot::DerefArg0, AggregateLoadDst::Dest)),
            swap_cells: false,
        }
    }
}

/// `RefCell::take(&self) -> T`: loads the inner value from the `RefCell`'s heap (`deref_arg0`).
pub struct RefCellTakeModel;

impl CallModel for RefCellTakeModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 1 && is_ref_cell(sig.path) && method_of(sig.path) == "take"
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(cell_heap) = nodes.deref_arg0 {
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: cell_heap,
            });
        }
    }

    fn needs_deref_arg0(&self) -> bool {
        true
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            load: Some((AggregateSlot::DerefArg0, AggregateLoadDst::Dest)),
            ..AggregateSpec::default()
        }
    }
}

/// `RefCell::swap(&self, other: &RefCell<T>)`: swaps the inner values stored in
/// both `RefCell` heaps via `&self` interior mutability using dedicated per-call
/// scratchpad temporaries (`swap_temps`) so unrelated `swap()` calls never
/// cross-contaminate through a shared `()` destination local.
pub struct RefCellSwapModel;

impl CallModel for RefCellSwapModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 2 && is_ref_cell(sig.path) && method_of(sig.path) == "swap"
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        let (Some(heap_a), Some(Some(other_ref)), Some([heap_b, val_a, val_b])) = (
            nodes.deref_arg0,
            nodes.args.get(1).copied(),
            nodes.swap_temps,
        ) else {
            return;
        };
        out.add(Constraint::Load {
            dst: heap_b,
            src: other_ref,
        });
        out.add(Constraint::Load {
            dst: val_a,
            src: heap_a,
        });
        out.add(Constraint::Load {
            dst: val_b,
            src: heap_b,
        });
        out.add(Constraint::Store {
            dst: heap_a,
            src: val_b,
        });
        out.add(Constraint::Store {
            dst: heap_b,
            src: val_a,
        });
    }

    fn needs_deref_arg0(&self) -> bool {
        true
    }

    fn needs_swap_temps(&self) -> bool {
        true
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            swap_cells: true,
            ..AggregateSpec::default()
        }
    }
}

/// `Semaphore::{new, const_new}`, `Barrier::new`, `Condvar::new`, `Notify::{new, const_new}`:
/// pure value constructors for synchronization primitives that hold no user pointer.
/// Emitting no constraints leaves the destination local without a spurious heap pointee so
/// `value_flow_succ` / `stored_into` links the constructor site cleanly to the `Arc`/`Box`
/// heap slot (or stack variable) that workers actually dereference.
pub struct SyncValueNewModel;

impl CallModel for SyncValueNewModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        is_sync_value_new_path(sig.path)
    }

    fn emit(&self, _nodes: &CallNodes, _out: &mut ConstraintSet) {}
}

/// `Mutex::new`, `RwLock::new`, `RefCell::new`, `UnsafeCell::new`, `Cell::new`:
/// allocates a fresh object for the container and stores the initial inner value
/// without copying it onto the container node itself (so `Mutex::new(inner_lock)`
/// never aliases `inner_lock`).
pub struct SyncContainerNewModel;

impl CallModel for SyncContainerNewModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        is_sync_container_new_path(sig.path)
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

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            store: Some((AggregateSlot::Dest, AggregateStoreSrc::Arg(0))),
            ..AggregateSpec::default()
        }
    }
}

/// Zero-deref transparent/address-preserving wrappers (`Pin` constructors/unwraps,
/// `NonNull::{new, new_unchecked, as_ptr}`, `ManuallyDrop`, `Box::leak`,
/// stdlib iterator-identity `IntoIterator::into_iter`). Emits `Copy` only (no `Load`).
pub struct TransparentWrapperCopyModel;

impl CallModel for TransparentWrapperCopyModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        if sig.n_args < 1 {
            return false;
        }
        let self_ty = sig
            .first_subst_outer_adt_path()
            .or_else(|| sig.first_subst_arg());
        is_transparent_wrapper_copy_path(sig.path, self_ty)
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

/// Single-deref pointer/wrapper references and 2-hop cell accessors:
/// `NonNull::{as_ref, as_mut}`, `Pin::{as_ref, as_mut}` / `Deref`,
/// `Box::{deref, deref_mut}` / `Deref`, `Vec::{deref, deref_mut}` / `Deref`,
/// `tokio::sync::watch::Ref::deref`, `UnsafeCell::{get, get_mut, into_inner}`,
/// and `Cell::{as_ptr, get_mut, into_inner}`. Emits `Load` only (no `Copy`),
/// plus aggregate field loading for by-value `into_inner` calls.
pub struct PointerRefDerefModel;

impl CallModel for PointerRefDerefModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        if sig.n_args < 1 {
            return false;
        }
        let self_ty = sig
            .first_subst_outer_adt_path()
            .or_else(|| sig.first_subst_arg());
        is_pointer_ref_deref_path(sig.path, self_ty)
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(Some(arg0)) = nodes.args.first().copied() {
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: arg0,
            });
        }
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        // `AggregateLoadDst::Dest` automatically skips reference/raw-pointer/`Pin`
        // return types, so this activates strictly for by-value `Cell::into_inner`
        // and `UnsafeCell::into_inner` returning a composite `T`.
        AggregateSpec {
            load: Some((AggregateSlot::Arg0, AggregateLoadDst::Dest)),
            ..AggregateSpec::default()
        }
    }
}

/// Guard/ref projection combinators (`MutexGuard::map`, `RwLock*Guard::map`,
/// `Mapped*Guard::map`, `Ref::map`, `RefMut::map`, `try_map`, `filter_map`):
/// forward the callback's projected reference (`closure_arg_ret` /
/// `closure_arg_ret_f0`) into `dest` and `dest.0`, falling back to `Copy + Load`
/// of `arg0` only when the callback is opaque (`closure_arg_ret` is `None`).
pub struct SyncGuardMapModel;

impl CallModel for SyncGuardMapModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 2 && is_sync_guard_map_path(sig.path)
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(clo_ret) = nodes.closure_arg_ret {
            out.add(Constraint::Copy {
                dst: nodes.dest,
                src: clo_ret,
            });
            if let Some(clo_f0) = nodes.closure_arg_ret_f0 {
                out.add(Constraint::Copy {
                    dst: nodes.dest,
                    src: clo_f0,
                });
            }
            if let Some(f0) = nodes.dest_field0 {
                out.add(Constraint::Copy {
                    dst: f0,
                    src: clo_ret,
                });
                if let Some(clo_f0) = nodes.closure_arg_ret_f0 {
                    out.add(Constraint::Copy {
                        dst: f0,
                        src: clo_f0,
                    });
                }
            }
        } else if let Some(Some(arg0)) = nodes.args.first().copied() {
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
    }

    fn needs_dest_fields(&self) -> bool {
        true
    }
}

/// Lock acquisitions, guard derefs, `RefCell`/`Ref`/`RefMut` borrows/derefs,
/// and `OnceLock`/`LazyLock`/`LazyCell`/`once_cell` deref/get/force.
/// Emits `Copy + Load` from `arg0` to `dest`.
pub struct SyncLockAndDerefModel;

impl CallModel for SyncLockAndDerefModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        if sig.n_args < 1 {
            return false;
        }
        let self_ty = sig
            .first_subst_outer_adt_path()
            .or_else(|| sig.first_subst_arg());
        is_sync_lock_or_deref_path(sig.path, self_ty)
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
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args >= 2 && is_condvar_wait_path(sig.path)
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

/// `Cell::set(&self, val)`: peels `&self` via `deref_arg0` (`H_cell`) and stores
/// `val` into `H_cell`, matching the 2-hop invariant established by
/// `SyncContainerNewModel` and static/const container seeding.
pub struct CellSetModel;

impl CallModel for CellSetModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 2 && is_plain_cell(sig.path) && method_of(sig.path) == "set"
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let (Some(cell_heap), Some(Some(val))) =
            (nodes.deref_arg0, nodes.args.get(1).copied())
        {
            out.add(Constraint::Store {
                dst: cell_heap,
                src: val,
            });
        }
    }

    fn needs_deref_arg0(&self) -> bool {
        true
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            store: Some((AggregateSlot::DerefArg0, AggregateStoreSrc::Arg(1))),
            ..AggregateSpec::default()
        }
    }
}

/// `Cell::replace(&self, val) -> T`: loads the previous inner value from
/// `deref_arg0` (`H_cell`) into `dest` and writes `val` into `H_cell`.
pub struct CellReplaceModel;

impl CallModel for CellReplaceModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 2 && is_plain_cell(sig.path) && method_of(sig.path) == "replace"
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(cell_heap) = nodes.deref_arg0 {
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: cell_heap,
            });
            if let Some(Some(val)) = nodes.args.get(1).copied() {
                out.add(Constraint::Store {
                    dst: cell_heap,
                    src: val,
                });
            }
        }
    }

    fn needs_deref_arg0(&self) -> bool {
        true
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            store: Some((AggregateSlot::DerefArg0, AggregateStoreSrc::Arg(1))),
            load: Some((AggregateSlot::DerefArg0, AggregateLoadDst::Dest)),
            swap_cells: false,
        }
    }
}

/// `Cell::{get, take}(&self) -> T`: loads the inner value from `deref_arg0` (`H_cell`).
pub struct CellGetTakeModel;

impl CallModel for CellGetTakeModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 1
            && is_plain_cell(sig.path)
            && matches!(method_of(sig.path), "get" | "take")
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(cell_heap) = nodes.deref_arg0 {
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: cell_heap,
            });
        }
    }

    fn needs_deref_arg0(&self) -> bool {
        true
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            load: Some((AggregateSlot::DerefArg0, AggregateLoadDst::Dest)),
            ..AggregateSpec::default()
        }
    }
}

/// `Cell::swap(&self, other: &Cell<T>)`: swaps the inner values stored in both
/// 2-hop `Cell` heaps via dedicated per-call scratchpads (`swap_temps`) so
/// unrelated `swap()` calls sharing `_0: ()` never cross-contaminate.
pub struct CellSwapModel;

impl CallModel for CellSwapModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 2 && is_plain_cell(sig.path) && method_of(sig.path) == "swap"
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        let (Some(heap_a), Some(Some(other_ref)), Some([heap_b, val_a, val_b])) = (
            nodes.deref_arg0,
            nodes.args.get(1).copied(),
            nodes.swap_temps,
        ) else {
            return;
        };
        out.add(Constraint::Load {
            dst: heap_b,
            src: other_ref,
        });
        out.add(Constraint::Load {
            dst: val_a,
            src: heap_a,
        });
        out.add(Constraint::Load {
            dst: val_b,
            src: heap_b,
        });
        out.add(Constraint::Store {
            dst: heap_a,
            src: val_b,
        });
        out.add(Constraint::Store {
            dst: heap_b,
            src: val_a,
        });
    }

    fn needs_deref_arg0(&self) -> bool {
        true
    }

    fn needs_swap_temps(&self) -> bool {
        true
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            swap_cells: true,
            ..AggregateSpec::default()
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
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        is_collection_new_path(sig.path, sig.first_subst_arg())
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
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        if sig.n_args != 1 {
            return false;
        }
        is_container_iter_create_path(sig.path, sig.first_subst_arg())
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
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        let method = method_of(sig.path);
        if is_vec_path(sig.path) {
            return (sig.n_args == 2 && method == "push")
                || (sig.n_args == 3 && method == "insert");
        }
        if is_vec_deque_path(sig.path) {
            return (sig.n_args == 2 && matches!(method, "push_back" | "push_front"))
                || (sig.n_args == 3 && method == "insert");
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

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            store: Some((AggregateSlot::ContainerElem, AggregateStoreSrc::LastArg)),
            ..AggregateSpec::default()
        }
    }
}

/// `HashMap::insert` and `BTreeMap::insert` (`(&mut self, key, val) -> Option<V>`):
/// stores the inserted value into `H_map[*]` and loads any previously stored
/// value into the returned by-value `Option<V>`.
pub struct MapInsertModel;

impl CallModel for MapInsertModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 3 && is_map_path(sig.path) && method_of(sig.path) == "insert"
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

    fn needs_dest_fields(&self) -> bool {
        true
    }

    fn needs_container_elem_addr(&self) -> bool {
        true
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            store: Some((AggregateSlot::ContainerElem, AggregateStoreSrc::Arg(2))),
            load: Some((AggregateSlot::ContainerElem, AggregateLoadDst::DestField0)),
            swap_cells: false,
        }
    }
}

/// `HashMap::try_insert` (`(&mut self, key, val) -> Result<&mut V, OccupiedError>`):
/// stores `val` into `H_map[*]` and returns a reference (`&mut V`) pointing to `H_map[*]`.
pub struct MapTryInsertModel;

impl CallModel for MapTryInsertModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 3 && is_map_path(sig.path) && method_of(sig.path) == "try_insert"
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

    fn needs_dest_fields(&self) -> bool {
        true
    }

    fn needs_container_elem_addr(&self) -> bool {
        true
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            store: Some((AggregateSlot::ContainerElem, AggregateStoreSrc::Arg(2))),
            ..AggregateSpec::default()
        }
    }
}

/// `HashMap::{get, get_mut}` and `BTreeMap::{get, get_mut}` (`(&self, &key) -> Option<&V>`):
/// returns a reference pointing to `H_map[*]` in both `dest` and its `Some`
/// payload `dest.0`, preserving exact reference indirection for `*r`,
/// `Arc::clone(r)`, `*get_mut = v`, and `Box<dyn Trait>` derefs without
/// tainting individual stored singletons as summary allocations.
pub struct MapGetRefModel;

impl CallModel for MapGetRefModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 2
            && is_map_path(sig.path)
            && matches!(method_of(sig.path), "get" | "get_mut")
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

    fn needs_dest_fields(&self) -> bool {
        true
    }

    fn needs_container_elem_addr(&self) -> bool {
        true
    }
}

/// `HashMap::remove` and `BTreeMap::remove` (`(&mut self, &key) -> Option<V>`):
/// loads by-value elements stored in `H_map[*]` into `dest` and `dest.0`.
pub struct MapRemoveModel;

impl CallModel for MapRemoveModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 2 && is_map_path(sig.path) && method_of(sig.path) == "remove"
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

    fn needs_dest_fields(&self) -> bool {
        true
    }

    fn needs_container_elem_addr(&self) -> bool {
        true
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            load: Some((AggregateSlot::ContainerElem, AggregateLoadDst::DestField0)),
            ..AggregateSpec::default()
        }
    }
}

/// `HashMap::entry` and `BTreeMap::entry` (`(&mut self, key) -> Entry<'_, K, V>`):
/// binds both the `Entry` enum slot and its variant payload `dest.0`
/// (`Entry::Occupied(o)` / `Entry::Vacant(v)`) to the map's indexed element
/// address `H_map[*]`.
pub struct MapEntryModel;

impl CallModel for MapEntryModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 2 && is_map_path(sig.path) && method_of(sig.path) == "entry"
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

    fn needs_dest_fields(&self) -> bool {
        true
    }

    fn needs_container_elem_addr(&self) -> bool {
        true
    }
}

/// `Entry::or_insert(self, val) -> &mut V` and `VacantEntry::insert(self, val) -> &mut V`:
/// writes `val` directly into `*entry` (`H_map[*]`) and returns `&mut V` (`Copy` of `entry`).
pub struct MapEntryOrInsertModel;

impl CallModel for MapEntryOrInsertModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 2
            && is_map_entry_type_path(sig.path)
            && ((sig.path.contains("::Entry::") && method_of(sig.path) == "or_insert")
                || (sig.path.contains("::VacantEntry::") && method_of(sig.path) == "insert"))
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

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            store: Some((AggregateSlot::Arg0, AggregateStoreSrc::Arg(1))),
            ..AggregateSpec::default()
        }
    }
}

/// `Entry::{or_insert_with, or_insert_with_key}(self, f) -> &mut V`:
/// stores the closure argument's return value (`closure_arg_ret`, not the closure
/// environment heap!) into `*entry` (`H_map[*]`) and returns `&mut V`.
pub struct MapEntryOrInsertWithModel;

impl CallModel for MapEntryOrInsertWithModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 2
            && is_map_entry_type_path(sig.path)
            && sig.path.contains("::Entry::")
            && matches!(method_of(sig.path), "or_insert_with" | "or_insert_with_key")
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

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            store: Some((AggregateSlot::Arg0, AggregateStoreSrc::ClosureRet)),
            ..AggregateSpec::default()
        }
    }
}

/// `Entry::or_default(self) -> &mut V` and `OccupiedEntry::into_mut(self) -> &mut V`.
pub struct MapEntryPassThroughModel;

impl CallModel for MapEntryPassThroughModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 1
            && is_map_entry_type_path(sig.path)
            && ((sig.path.contains("::Entry::") && method_of(sig.path) == "or_default")
                || (sig.path.contains("::OccupiedEntry::") && method_of(sig.path) == "into_mut"))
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
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 1
            && is_map_entry_type_path(sig.path)
            && sig.path.contains("::OccupiedEntry::")
            && matches!(method_of(sig.path), "get" | "get_mut" | "remove")
    }

    fn emit(&self, nodes: &CallNodes, out: &mut ConstraintSet) {
        if let Some(Some(entry)) = nodes.args.first().copied() {
            out.add(Constraint::Load {
                dst: nodes.dest,
                src: entry,
            });
        }
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        // Activates strictly for by-value `remove(self) -> V` (`get`/`get_mut` return `&V`).
        AggregateSpec {
            load: Some((AggregateSlot::Arg0, AggregateLoadDst::Dest)),
            ..AggregateSpec::default()
        }
    }
}

/// `OccupiedEntry::insert(&mut self, val) -> V`:
/// peels `&mut self` via `deref_arg0` (`{ H_map[*] }`), writes `val` into `H_map[*]`,
/// and loads previous elements into by-value return `dest`.
pub struct OccupiedEntryInsertModel;

impl CallModel for OccupiedEntryInsertModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 2
            && is_map_entry_type_path(sig.path)
            && sig.path.contains("::OccupiedEntry::")
            && method_of(sig.path) == "insert"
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

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            store: Some((AggregateSlot::DerefArg0, AggregateStoreSrc::Arg(1))),
            load: Some((AggregateSlot::DerefArg0, AggregateLoadDst::Dest)),
            swap_cells: false,
        }
    }
}

/// `slice::{get, get_mut, first, first_mut, last, last_mut}` and
/// `VecDeque::{get, get_mut, front, front_mut, back, back_mut}`:
/// return `Option<&T>` / `Option<&mut T>` pointing to `H_container[*]`.
pub struct SliceOrDequeGetRefModel;

impl CallModel for SliceOrDequeGetRefModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args >= 1 && is_slice_or_deque_get_ref_path(sig.path)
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

    fn needs_dest_fields(&self) -> bool {
        true
    }

    fn needs_container_elem_addr(&self) -> bool {
        true
    }
}

/// `Vec::pop` and `VecDeque::{pop_front, pop_back}` (`(&mut self) -> Option<T>`):
/// load by-value elements stored in `H_container[*]`.
pub struct VecPopModel;

impl CallModel for VecPopModel {
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        sig.n_args == 1 && is_vec_or_deque_pop_path(sig.path)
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

    fn needs_dest_fields(&self) -> bool {
        true
    }

    fn needs_container_elem_addr(&self) -> bool {
        true
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            load: Some((AggregateSlot::ContainerElem, AggregateLoadDst::DestField0)),
            ..AggregateSpec::default()
        }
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
    fn matches<'tcx>(&self, sig: &CallSig<'_, 'tcx>) -> bool {
        if sig.n_args != 1 {
            return false;
        }
        is_std_iter_next_path(sig.path, sig.first_subst_arg())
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

    fn needs_dest_fields(&self) -> bool {
        true
    }

    fn needs_deref_arg0(&self) -> bool {
        true
    }

    fn aggregate_spec(&self) -> AggregateSpec {
        AggregateSpec {
            load: Some((AggregateSlot::DerefArg0, AggregateLoadDst::IterNextPayload)),
            ..AggregateSpec::default()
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
        assert!(is_transparent_wrapper_copy_path(
            "core::ops::deref::Deref::deref",
            Some("core::mem::ManuallyDrop<i32>")
        ));
        // `UnsafeCell::{get, get_mut, into_inner}`, `Cell::{as_ptr, get_mut, into_inner}`,
        // and `<Vec<T> as Deref>::deref` must hit `PointerRefDerefModel` (`Load`), NOT `Copy`.
        assert!(!is_transparent_wrapper_copy_path("core::cell::UnsafeCell::get", None));
        assert!(!is_transparent_wrapper_copy_path("core::cell::UnsafeCell::get_mut", None));
        assert!(!is_transparent_wrapper_copy_path("core::cell::UnsafeCell::into_inner", None));
        assert!(!is_transparent_wrapper_copy_path("core::cell::Cell::as_ptr", None));
        assert!(!is_transparent_wrapper_copy_path("core::cell::Cell::get_mut", None));
        assert!(!is_transparent_wrapper_copy_path(
            "core::ops::deref::Deref::deref",
            Some("alloc::vec::Vec<i32>")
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
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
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
        assert!(is_pointer_ref_deref_path("core::cell::UnsafeCell::get", None));
        assert!(is_pointer_ref_deref_path("core::cell::UnsafeCell::get_mut", None));
        assert!(is_pointer_ref_deref_path("core::cell::UnsafeCell::into_inner", None));
        assert!(is_pointer_ref_deref_path("core::cell::Cell::as_ptr", None));
        assert!(is_pointer_ref_deref_path("core::cell::Cell::get_mut", None));
        assert!(is_pointer_ref_deref_path("core::cell::Cell::into_inner", None));
        assert!(is_pointer_ref_deref_path("alloc::vec::Vec::deref", None));
        assert!(is_pointer_ref_deref_path(
            "core::ops::deref::Deref::deref",
            Some("core::pin::Pin<&mut i32>")
        ));
        assert!(is_pointer_ref_deref_path(
            "core::ops::deref::Deref::deref",
            Some("alloc::boxed::Box<i32>")
        ));
        assert!(is_pointer_ref_deref_path(
            "core::ops::deref::Deref::deref",
            Some("alloc::vec::Vec<i32>")
        ));
        assert!(is_pointer_ref_deref_path(
            "core::ops::deref::Deref::deref",
            Some("tokio::sync::watch::Ref<'_, i32>")
        ));

        let mut load_cs = ConstraintSet::default();
        PointerRefDerefModel.emit(
            &CallNodes {
                dest: 0,
                dest_field0: None,
                dest_field0_1: None,
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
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
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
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
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![Some(outer)],
                mut_ref_args: smallvec![false],
                fresh_heap: 99,
                fresh_ptr: None,
            },
            &mut cs,
        );

        let res = Solver::new(arena.loc_count()).solve(&cs, &mut arena);
        assert!(res.points_to(outer).contains(outer_heap));
        assert!(!res.points_to(outer).contains(inner_heap));
        assert!(res.points_to(guard).contains(outer_heap));
        assert!(res.points_to(guard).contains(inner_heap));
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
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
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
        use crate::memory::pta::loc::AllocSite;

        assert!(is_plain_cell("core::cell::Cell::set"));
        assert!(is_plain_cell("std::cell::Cell::swap"));
        assert!(!is_plain_cell("core::cell::RefCell::replace"));
        assert!(!is_plain_cell("core::cell::UnsafeCell::get"));
        assert!(!is_plain_cell("core::cell::OnceCell::get"));
        assert!(!is_plain_cell("core::cell::LazyCell::get"));
        assert!(CellSetModel.needs_deref_arg0());
        assert!(CellReplaceModel.needs_deref_arg0());
        assert!(CellGetTakeModel.needs_deref_arg0());
        assert!(CellSwapModel.needs_deref_arg0());
        assert!(CellSwapModel.needs_swap_temps());
        assert!(RefCellSwapModel.needs_swap_temps());

        // End-to-end 2-hop flow starting from `SyncContainerNewModel` (`Cell::new`):
        // cell_a = Cell::new(init_a); cell_b = Cell::new(init_b);
        // cell_a.set(val_a); cell_a.swap(&cell_b);
        // out_b = cell_b.get(); raw_ptr = cell_b.as_ptr(); out_via_raw = *raw_ptr;
        // Also verify a SECOND unrelated swap sharing the SAME `_0: ()` dest does NOT leak!
        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let ctx = Context::empty();
        let cell_a_slot = arena.var_ctx(ctx.clone(), 0, 0, empty);
        let cell_a_heap = arena.heap(AllocSite { func: 0, bb: 0, idx: 1 }, empty);
        let cell_a_ref = arena.var_ctx(ctx.clone(), 0, 1, empty);
        let deref_a = arena.var_ctx(ctx.clone(), 0, 2, empty);

        let cell_b_slot = arena.var_ctx(ctx.clone(), 0, 3, empty);
        let cell_b_heap = arena.heap(AllocSite { func: 0, bb: 1, idx: 1 }, empty);
        let cell_b_ref = arena.var_ctx(ctx.clone(), 0, 4, empty);
        let deref_b = arena.var_ctx(ctx.clone(), 0, 5, empty);

        let init_a = arena.var_ctx(ctx.clone(), 0, 6, empty);
        let target_init_a = arena.heap(AllocSite { func: 0, bb: 2, idx: 1 }, empty);
        let val_a = arena.var_ctx(ctx.clone(), 0, 7, empty);
        let target_val_a = arena.heap(AllocSite { func: 0, bb: 3, idx: 1 }, empty);

        let shared_unit_dest = arena.var_ctx(ctx.clone(), 0, 8, empty);
        let swap1_t = [
            arena.var_ctx(ctx.clone(), 0, 9, empty),
            arena.var_ctx(ctx.clone(), 0, 10, empty),
            arena.var_ctx(ctx.clone(), 0, 11, empty),
        ];
        let out_b = arena.var_ctx(ctx.clone(), 0, 12, empty);
        let raw_b = arena.var_ctx(ctx.clone(), 0, 13, empty);
        let out_via_raw = arena.var_ctx(ctx.clone(), 0, 14, empty);

        // Unrelated pair of cells swapped using the SAME `shared_unit_dest`:
        let cell_c_slot = arena.var_ctx(ctx.clone(), 0, 15, empty);
        let cell_c_heap = arena.heap(AllocSite { func: 0, bb: 4, idx: 1 }, empty);
        let cell_c_ref = arena.var_ctx(ctx.clone(), 0, 16, empty);
        let deref_c = arena.var_ctx(ctx.clone(), 0, 17, empty);
        let cell_d_slot = arena.var_ctx(ctx.clone(), 0, 18, empty);
        let cell_d_heap = arena.heap(AllocSite { func: 0, bb: 5, idx: 1 }, empty);
        let cell_d_ref = arena.var_ctx(ctx.clone(), 0, 19, empty);
        let deref_d = arena.var_ctx(ctx.clone(), 0, 20, empty);
        let val_c = arena.var_ctx(ctx.clone(), 0, 21, empty);
        let target_c = arena.heap(AllocSite { func: 0, bb: 6, idx: 1 }, empty);
        let swap2_t = [
            arena.var_ctx(ctx.clone(), 0, 22, empty),
            arena.var_ctx(ctx.clone(), 0, 23, empty),
            arena.var_ctx(ctx.clone(), 0, 24, empty),
        ];
        let out_d = arena.var_ctx(ctx, 0, 25, empty);

        let mut cs = ConstraintSet::default();
        cs.add(Constraint::AddressOf { dst: init_a, obj: target_init_a });
        cs.add(Constraint::AddressOf { dst: val_a, obj: target_val_a });
        cs.add(Constraint::AddressOf { dst: val_c, obj: target_c });

        SyncContainerNewModel.emit(
            &CallNodes {
                dest: cell_a_slot,
                dest_field0: None,
                dest_field0_1: None,
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![Some(init_a)],
                mut_ref_args: smallvec![false],
                fresh_heap: cell_a_heap,
                fresh_ptr: None,
            },
            &mut cs,
        );
        SyncContainerNewModel.emit(
            &CallNodes {
                dest: cell_b_slot,
                dest_field0: None,
                dest_field0_1: None,
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![None],
                mut_ref_args: smallvec![false],
                fresh_heap: cell_b_heap,
                fresh_ptr: None,
            },
            &mut cs,
        );
        SyncContainerNewModel.emit(
            &CallNodes {
                dest: cell_c_slot,
                dest_field0: None,
                dest_field0_1: None,
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![Some(val_c)],
                mut_ref_args: smallvec![false],
                fresh_heap: cell_c_heap,
                fresh_ptr: None,
            },
            &mut cs,
        );
        SyncContainerNewModel.emit(
            &CallNodes {
                dest: cell_d_slot,
                dest_field0: None,
                dest_field0_1: None,
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![None],
                mut_ref_args: smallvec![false],
                fresh_heap: cell_d_heap,
                fresh_ptr: None,
            },
            &mut cs,
        );

        cs.add(Constraint::AddressOf { dst: cell_a_ref, obj: cell_a_slot });
        cs.add(Constraint::AddressOf { dst: cell_b_ref, obj: cell_b_slot });
        cs.add(Constraint::AddressOf { dst: cell_c_ref, obj: cell_c_slot });
        cs.add(Constraint::AddressOf { dst: cell_d_ref, obj: cell_d_slot });
        cs.add(Constraint::Load { dst: deref_a, src: cell_a_ref });
        cs.add(Constraint::Load { dst: deref_b, src: cell_b_ref });
        cs.add(Constraint::Load { dst: deref_c, src: cell_c_ref });
        cs.add(Constraint::Load { dst: deref_d, src: cell_d_ref });

        CellSetModel.emit(
            &CallNodes {
                dest: shared_unit_dest,
                dest_field0: None,
                dest_field0_1: None,
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: Some(deref_a),
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![Some(cell_a_ref), Some(val_a)],
                mut_ref_args: smallvec![false, false],
                fresh_heap: 98,
                fresh_ptr: None,
            },
            &mut cs,
        );
        CellSwapModel.emit(
            &CallNodes {
                dest: shared_unit_dest,
                dest_field0: None,
                dest_field0_1: None,
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: Some(deref_a),
                swap_temps: Some(swap1_t),
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![Some(cell_a_ref), Some(cell_b_ref)],
                mut_ref_args: smallvec![false, false],
                fresh_heap: 97,
                fresh_ptr: None,
            },
            &mut cs,
        );
        // Second unrelated swap using the EXACT SAME `shared_unit_dest`:
        CellSwapModel.emit(
            &CallNodes {
                dest: shared_unit_dest,
                dest_field0: None,
                dest_field0_1: None,
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: Some(deref_c),
                swap_temps: Some(swap2_t),
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![Some(cell_c_ref), Some(cell_d_ref)],
                mut_ref_args: smallvec![false, false],
                fresh_heap: 96,
                fresh_ptr: None,
            },
            &mut cs,
        );
        CellGetTakeModel.emit(
            &CallNodes {
                dest: out_b,
                dest_field0: None,
                dest_field0_1: None,
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: Some(deref_b),
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![Some(cell_b_ref)],
                mut_ref_args: smallvec![false],
                fresh_heap: 95,
                fresh_ptr: None,
            },
            &mut cs,
        );
        CellGetTakeModel.emit(
            &CallNodes {
                dest: out_d,
                dest_field0: None,
                dest_field0_1: None,
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: Some(deref_d),
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![Some(cell_d_ref)],
                mut_ref_args: smallvec![false],
                fresh_heap: 94,
                fresh_ptr: None,
            },
            &mut cs,
        );
        // `Cell::as_ptr` (`PointerRefDerefModel`) -> `*raw_b`:
        PointerRefDerefModel.emit(
            &CallNodes {
                dest: raw_b,
                dest_field0: None,
                dest_field0_1: None,
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![Some(cell_b_ref)],
                mut_ref_args: smallvec![false],
                fresh_heap: 93,
                fresh_ptr: None,
            },
            &mut cs,
        );
        cs.add(Constraint::Load { dst: out_via_raw, src: raw_b });

        let res = Solver::new(arena.loc_count()).solve(&cs, &mut arena);
        // Values from both `Cell::new(init_a)` and `cell_a.set(val_a)` flow into `cell_b`:
        assert!(res.points_to(out_b).contains(target_init_a));
        assert!(res.points_to(out_b).contains(target_val_a));
        // `*cell_b.as_ptr()` sees the exact same inner values at exact 2-hop indirection:
        assert!(res.points_to(raw_b).contains(cell_b_heap));
        assert!(res.points_to(out_via_raw).contains(target_init_a));
        assert!(res.points_to(out_via_raw).contains(target_val_a));
        // Unrelated `cell_c.swap(&cell_d)` stays 100% isolated despite sharing `shared_unit_dest`:
        assert!(res.points_to(out_d).contains(target_c));
        assert!(!res.points_to(out_d).contains(target_val_a));
        assert!(!res.points_to(out_b).contains(target_c));
        // Neither cell variable itself leaks its inner values onto `V_cell`:
        assert!(!res.points_to(cell_a_slot).contains(target_val_a));

        let mut repl_cs = ConstraintSet::default();
        CellReplaceModel.emit(
            &CallNodes {
                dest: 0,
                dest_field0: None,
                dest_field0_1: None,
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: Some(11),
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![Some(1u32), Some(2u32)],
                mut_ref_args: smallvec![false, false],
                fresh_heap: 9,
                fresh_ptr: None,
            },
            &mut repl_cs,
        );
        assert!(repl_cs.iter().any(|c| *c == Constraint::Load { dst: 0, src: 11 }));
        assert!(repl_cs.iter().any(|c| *c == Constraint::Store { dst: 11, src: 2 }));
    }

    #[test]
    fn deref_trait_self_ty_matcher_anchors_outermost_type_and_rejects_nested_hijacks() {
        assert!(is_known_deref_trait_path("core::ops::deref::Deref::deref"));
        assert!(is_known_deref_trait_path("std::ops::DerefMut::deref_mut"));
        assert!(!is_known_deref_trait_path("my_crate::Foo::deref"));

        let deref = "core::ops::deref::Deref::deref";
        // Outermost guard/lazy types route to `SyncLockAndDerefModel`, NOT `Vec`/`Box`/`ManuallyDrop`.
        assert!(is_sync_lock_deref_self_ty("std::sync::MutexGuard<'_, i32>"));
        assert!(is_sync_lock_deref_self_ty(
            "std::sync::MutexGuard<'_, alloc::vec::Vec<i32>>"
        ));
        assert!(!is_transparent_wrapper_copy_path(
            deref,
            Some("std::sync::MutexGuard<'_, alloc::vec::Vec<i32>>")
        ));
        assert!(!is_pointer_ref_deref_path(
            deref,
            Some("std::sync::MutexGuard<'_, alloc::vec::Vec<i32>>")
        ));
        assert!(is_sync_lock_deref_self_ty("tokio::sync::mutex::MappedMutexGuard<'_, i32>"));
        assert!(is_sync_lock_deref_self_ty("core::cell::Ref<'_, i32>"));
        assert!(is_sync_lock_deref_self_ty("core::cell::RefMut<'_, i32>"));
        assert!(is_sync_lock_deref_self_ty("std::sync::LazyLock<i32>"));
        assert!(!is_sync_lock_deref_self_ty("tokio::sync::watch::Ref<'_, i32>"));

        // Outermost `Box`/`Pin`/`Vec` route to `PointerRefDerefModel`, even when wrapping guards/vecs.
        assert!(is_pointer_ref_deref_path(
            deref,
            Some("alloc::boxed::Box<alloc::vec::Vec<i32>>")
        ));
        assert!(is_pointer_ref_deref_path(
            deref,
            Some("core::pin::Pin<&mut alloc::vec::Vec<i32>>")
        ));
        assert!(!is_sync_lock_deref_self_ty(
            "alloc::boxed::Box<std::sync::MutexGuard<'_, i32>>"
        ));
        assert!(!is_sync_lock_deref_self_ty(
            "core::mem::ManuallyDrop<std::sync::MutexGuard<'_, i32>>"
        ));

        // Arbitrary user wrappers containing stdlib types MUST NOT be hijacked by any model.
        for user_ty in [
            "my_crate::Wrapper<alloc::vec::Vec<i32>>",
            "my_crate::Wrapper<alloc::boxed::Box<i32>>",
            "my_crate::Wrapper<core::pin::Pin<&mut i32>>",
            "my_crate::Wrapper<core::mem::ManuallyDrop<i32>>",
            "my_crate::Wrapper<std::sync::MutexGuard<'_, i32>>",
            "my_crate::CustomWrapper<i32>",
        ] {
            assert!(!is_transparent_wrapper_copy_path(deref, Some(user_ty)), "{user_ty}");
            assert!(!is_pointer_ref_deref_path(deref, Some(user_ty)), "{user_ty}");
            assert!(!is_sync_lock_deref_self_ty(user_ty), "{user_ty}");
        }
    }

    #[test]
    fn static_seeded_global_two_hop_works_for_once_lock_and_refcell() {
        use crate::memory::pta::loc::{AllocSite, ProjElem};

        // Simulate `static GLOBAL: OnceLock<Arc<T>> = OnceLock::new()` seeded by
        // `builder::seed_static_container_slots`: `Global(key) -> Global(key | INNER_TAG)`.
        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let f0 = arena.extend_path(empty, ProjElem::Field(0));
        let ctx = Context::empty();

        let g_outer = arena.global(42, empty);
        let g_inner = arena.global(42 | (1u64 << 56), empty);
        let g_ref = arena.var_ctx(ctx.clone(), 0, 0, empty);
        let deref_g = arena.var_ctx(ctx.clone(), 0, 1, empty);
        let arc_val = arena.var_ctx(ctx.clone(), 0, 2, empty);
        let arc_heap = arena.heap(AllocSite { func: 0, bb: 0, idx: 1 }, empty);
        let opt_get = arena.var_ctx(ctx.clone(), 0, 3, empty);
        let opt_get_f0 = arena.var_ctx(ctx.clone(), 0, 3, f0);
        let loaded_arc = arena.var_ctx(ctx, 0, 4, empty);

        let mut cs = ConstraintSet::default();
        cs.add(Constraint::AddressOf { dst: g_outer, obj: g_inner });
        cs.add(Constraint::AddressOf { dst: g_ref, obj: g_outer });
        cs.add(Constraint::Load { dst: deref_g, src: g_ref });
        cs.add(Constraint::AddressOf { dst: arc_val, obj: arc_heap });

        OnceLockSetModel.emit(
            &CallNodes {
                dest: 99,
                dest_field0: None,
                dest_field1: None,
                dest_field0_1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: Some(deref_g),
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![Some(g_ref), Some(arc_val)],
                mut_ref_args: smallvec![false, false],
                fresh_heap: 98,
                fresh_ptr: None,
            },
            &mut cs,
        );
        OnceLockGetModel.emit(
            &CallNodes {
                dest: opt_get,
                dest_field0: Some(opt_get_f0),
                dest_field1: None,
                dest_field0_1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: Some(deref_g),
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![Some(g_ref)],
                mut_ref_args: smallvec![false],
                fresh_heap: 97,
                fresh_ptr: None,
            },
            &mut cs,
        );
        // `opt_get.unwrap().clone()` (`CloneModel` -> `Load(loaded_arc, opt_get_f0)`):
        cs.add(Constraint::Load { dst: loaded_arc, src: opt_get_f0 });

        let res = Solver::new(arena.loc_count()).solve(&cs, &mut arena);
        assert!(res.points_to(opt_get_f0).contains(g_inner));
        assert!(res.points_to(loaded_arc).contains(arc_heap));
        assert!(!res.points_to(arc_heap).contains(arc_heap));
    }

    #[test]
    fn watch_channel_init_flows_to_borrow_and_deref() {
        use crate::memory::pta::loc::{AllocSite, ProjElem};

        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let f0 = arena.extend_path(empty, ProjElem::Field(0));
        let f1 = arena.extend_path(empty, ProjElem::Field(1));
        let idx = arena.extend_path(empty, ProjElem::Index);
        let ctx = Context::empty();

        let init_val = arena.var_ctx(ctx.clone(), 0, 0, empty);
        let init_heap = arena.heap(AllocSite { func: 0, bb: 0, idx: 1 }, empty);
        let chan_pair = arena.var_ctx(ctx.clone(), 0, 1, empty);
        let tx = arena.var_ctx(ctx.clone(), 0, 1, f0);
        let rx = arena.var_ctx(ctx.clone(), 0, 1, f1);
        let chan_heap = arena.heap(AllocSite { func: 0, bb: 1, idx: 1 }, empty);
        let heap_ptr = arena.var_ctx(ctx.clone(), 0, 2, empty);
        let fresh_elem = arena.var_ctx(ctx.clone(), 0, 3, empty);
        let rx_ref = arena.var_ctx(ctx.clone(), 0, 4, empty);
        let rx_load = arena.var_ctx(ctx.clone(), 0, 5, empty);
        let rx_elem = arena.var_ctx(ctx.clone(), 0, 6, empty);
        let watch_ref = arena.var_ctx(ctx.clone(), 0, 7, empty);
        let watch_ref_addr = arena.var_ctx(ctx.clone(), 0, 8, empty);
        let deref_ref = arena.var_ctx(ctx.clone(), 0, 9, empty);
        let loaded_val = arena.var_ctx(ctx, 0, 10, empty);

        let mut cs = ConstraintSet::default();
        cs.add(Constraint::AddressOf { dst: init_val, obj: init_heap });
        cs.add(Constraint::AddressOf { dst: heap_ptr, obj: chan_heap });
        cs.add(Constraint::Offset { dst: fresh_elem, src: heap_ptr, suffix: idx });

        WatchChannelCreateModel.emit(
            &CallNodes {
                dest: chan_pair,
                dest_field0: Some(tx),
                dest_field1: Some(rx),
                dest_field0_1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: Some(fresh_elem),
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![Some(init_val)],
                mut_ref_args: smallvec![false],
                fresh_heap: chan_heap,
                fresh_ptr: None,
            },
            &mut cs,
        );
        cs.add(Constraint::AddressOf { dst: rx_ref, obj: rx });
        cs.add(Constraint::Load { dst: rx_load, src: rx_ref });
        cs.add(Constraint::Offset { dst: rx_elem, src: rx_load, suffix: idx });
        cs.add(Constraint::Offset { dst: rx_elem, src: rx_ref, suffix: idx });
        WatchRecvBorrowModel.emit(
            &CallNodes {
                dest: watch_ref,
                dest_field0: None,
                dest_field1: None,
                dest_field0_1: None,
                container_elem_addr: Some(rx_elem),
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![Some(rx_ref)],
                mut_ref_args: smallvec![false],
                fresh_heap: 99,
                fresh_ptr: None,
            },
            &mut cs,
        );
        cs.add(Constraint::AddressOf { dst: watch_ref_addr, obj: watch_ref });
        PointerRefDerefModel.emit(
            &CallNodes {
                dest: deref_ref,
                dest_field0: None,
                dest_field1: None,
                dest_field0_1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![Some(watch_ref_addr)],
                mut_ref_args: smallvec![false],
                fresh_heap: 98,
                fresh_ptr: None,
            },
            &mut cs,
        );
        cs.add(Constraint::Load { dst: loaded_val, src: deref_ref });

        let res = Solver::new(arena.loc_count()).solve(&cs, &mut arena);
        assert!(res.points_to(loaded_val).contains(init_heap));
        assert!(WatchChannelCreateModel.needs_fresh_heap_elem_addr());
    }

    #[test]
    fn sync_guard_map_prefers_callback_return_for_field_precision() {
        assert!(is_sync_guard_map_path("std::sync::MutexGuard::map"));
        assert!(is_sync_guard_map_path("core::cell::Ref::map"));
        assert!(is_sync_guard_map_path("core::cell::RefMut::filter_map"));
        assert!(!is_sync_guard_map_path("core::cell::RefCell::borrow"));

        let mut cs = ConstraintSet::default();
        SyncGuardMapModel.emit(
            &CallNodes {
                dest: 0,
                dest_field0: Some(10),
                dest_field1: None,
                dest_field0_1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: Some(5),
                closure_arg_ret_f0: Some(6),
                args: smallvec![Some(1), Some(2)],
                mut_ref_args: smallvec![false, false],
                fresh_heap: 9,
                fresh_ptr: None,
            },
            &mut cs,
        );
        assert!(cs.iter().any(|c| *c == Constraint::Copy { dst: 0, src: 5 }));
        assert!(cs.iter().any(|c| *c == Constraint::Copy { dst: 10, src: 6 }));
        assert!(!cs.iter().any(|c| matches!(c, Constraint::Copy { src: 1, .. })));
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
                dest_field1: None,
                container_elem_addr: Some(elem_addr),
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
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
                dest_field1: None,
                container_elem_addr: Some(elem_addr),
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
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
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: Some(deref_iter),
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![Some(iter_ref)],
                mut_ref_args: smallvec![true],
                fresh_heap: 96,
                fresh_ptr: None,
            },
            &mut cs,
        );

        let res = Solver::new(arena.loc_count()).solve(&cs, &mut arena);
        assert!(res.points_to(item_f0).contains(elem_obj));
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
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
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
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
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
                dest_field1: None,
                container_elem_addr: Some(elem_addr),
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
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
                dest_field1: None,
                container_elem_addr: Some(elem_addr),
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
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
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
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
                dest_field1: None,
                container_elem_addr: Some(elem_addr),
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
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
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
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
                dest_field1: None,
                container_elem_addr: Some(elem_addr),
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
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
                dest_field1: None,
                container_elem_addr: Some(moved_elem_addr),
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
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
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: Some(vals_deref),
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![Some(vals_iter_ref)],
                mut_ref_args: smallvec![true],
                fresh_heap: 90,
                fresh_ptr: None,
            },
            &mut cs,
        );

        let res = Solver::new(arena.loc_count()).solve(&cs, &mut arena);
        assert!(res.points_to(cloned_arc).contains(arc_heap));
        assert!(res.points_to(opt_remove_f0).contains(arc_heap));
        assert!(res.points_to(opt_remove_f0).contains(new_arc_heap));
        assert!(res.points_to(opt_remove_f0).contains(entry_arc_heap));
        assert!(!res.points_to(opt_remove_f0).contains(unrelated_heap));
        // Moved-map `.values()` iteration still yields `arc_heap`:
        assert!(res.points_to(vals_next_f0).contains(arc_heap));
        // `entry().or_insert(entry_arc)` must NOT corrupt `arc_heap` or create self-loop on `entry_arc_heap`:
        assert!(!res.points_to(arc_heap).contains(entry_arc_heap));
        assert!(!res.points_to(entry_arc_heap).contains(entry_arc_heap));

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
                dest_field1: None,
                container_elem_addr: Some(outer_elem),
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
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
                dest_field1: None,
                container_elem_addr: Some(outer_elem),
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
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
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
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
                dest_field1: None,
                container_elem_addr: Some(outer_elem),
                fresh_heap_elem_addr: None,
                deref_arg0: None,
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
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
                dest_field1: None,
                container_elem_addr: None,
                fresh_heap_elem_addr: None,
                deref_arg0: Some(g_vals_deref),
                swap_temps: None,
                closure_arg_ret: None,
                closure_arg_ret_f0: None,
                args: smallvec![Some(g_vals_iter_ref)],
                mut_ref_args: smallvec![true],
                fresh_heap: 82,
                fresh_ptr: None,
            },
            &mut cs2,
        );
        let res2 = Solver::new(arena.loc_count()).solve(&cs2, &mut arena);
        assert!(res2.points_to(inner_deref).contains(arc_heap));
        assert!(!res2.points_to(inner_deref).contains(outer_mu));
        assert!(!res2.points_to(outer_mu).contains(arc_heap));
        assert!(res2.points_to(g_vals_item_f0).contains(arc_heap));
        assert!(!res2.points_to(g_vals_item_f0).contains(outer_mu));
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
