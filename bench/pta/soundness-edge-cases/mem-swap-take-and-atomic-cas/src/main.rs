//! PTA Soundness Benchmark:
//! 1. `std::mem::swap(&mut a, &mut b)` swapping references to locks.
//! 2. `std::mem::take(&mut opt)` extracting `Option<Arc<Mutex<i32>>>`.
//! 3. `AtomicPtr::compare_exchange` (`&self` interior-mutability write) + `load`.
//! 4. `RefCell::replace` (`&self` interior-mutability write) + `borrow`.

use std::cell::RefCell;
use std::sync::atomic::{AtomicPtr, Ordering};
use std::sync::{Arc, Mutex};

#[inline(never)]
fn probe_m1_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_m2_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_swapped_a(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

#[inline(never)]
fn probe_taken(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 4;
}

#[inline(never)]
fn probe_refcell_replaced(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 5;
}

#[inline(never)]
fn probe_cas_orig(p: *mut i32) {
    unsafe {
        *p = 1;
    }
}

#[inline(never)]
fn probe_cas_loaded(p: *mut i32) {
    unsafe {
        *p = 2;
    }
}

#[inline(never)]
fn probe_other_ptr(p: *mut i32) {
    unsafe {
        *p = 3;
    }
}

fn main() {
    let m1 = Arc::new(Mutex::new(1));
    let m2 = Arc::new(Mutex::new(2));
    let m3 = Arc::new(Mutex::new(3));

    probe_m1_orig(&m1);
    probe_m2_orig(&m2);

    // 1. `std::mem::swap`: after swap, `ra` points to `m2`.
    let mut ra: &Mutex<i32> = &m1;
    let mut rb: &Mutex<i32> = &m2;
    std::mem::swap(&mut ra, &mut rb);
    probe_swapped_a(ra);

    // 2. `std::mem::take`: takes `Some(Arc::clone(&m1))`.
    let mut opt: Option<Arc<Mutex<i32>>> = Some(Arc::clone(&m1));
    if let Some(taken) = std::mem::take(&mut opt) {
        probe_taken(&taken);
    }

    // 3. `RefCell::replace`: replaces inner value via `&self`.
    let rc = RefCell::new(Arc::clone(&m3));
    let _old = rc.replace(Arc::clone(&m1));
    {
        let b = rc.borrow();
        probe_refcell_replaced(&b);
    }

    // 4. `AtomicPtr::compare_exchange`: stores `p1` via `&self` then loads it.
    let p1 = Box::into_raw(Box::new(10i32));
    let p2 = Box::into_raw(Box::new(20i32));
    let ap = AtomicPtr::new(std::ptr::null_mut::<i32>());
    let _ = ap.compare_exchange(
        std::ptr::null_mut(),
        p1,
        Ordering::SeqCst,
        Ordering::SeqCst,
    );
    let loaded = ap.load(Ordering::SeqCst);
    probe_cas_orig(p1);
    probe_cas_loaded(loaded);
    probe_other_ptr(p2);

    unsafe {
        drop(Box::from_raw(p1));
        drop(Box::from_raw(p2));
    }
}
