//! PTA Benchmark: Interior mutability through `Cell<*mut i32>` and `RefCell<Arc<Mutex<i32>>>`.
//!
//! Exercises `Cell::set`/`Cell::get` and `RefCell::borrow`/`borrow_mut` call
//! models to verify pointer and lock flow through interior-mutability cells
//! without falsely merging unrelated allocations.

use std::cell::{Cell, RefCell};
use std::sync::{Arc, Mutex};

#[inline(never)]
fn probe_cell_orig(p: *mut i32) {
    unsafe {
        *p = 1;
    }
}

#[inline(never)]
fn probe_cell_loaded(p: *mut i32) {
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

#[inline(never)]
fn probe_refcell_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_refcell_borrowed(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_other_mutex(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

fn main() {
    let p1 = Box::into_raw(Box::new(10i32));
    let p2 = Box::into_raw(Box::new(20i32));
    let cell = Cell::new(std::ptr::null_mut::<i32>());
    cell.set(p1);
    let loaded = cell.get();

    probe_cell_orig(p1);
    probe_cell_loaded(loaded);
    probe_other_ptr(p2);

    let m1 = Arc::new(Mutex::new(100));
    let m2 = Arc::new(Mutex::new(200));
    let rc = RefCell::new(Arc::clone(&m1));
    {
        let b = rc.borrow();
        probe_refcell_borrowed(&b);
    }
    probe_refcell_orig(&m1);
    probe_other_mutex(&m2);

    unsafe {
        drop(Box::from_raw(p1));
        drop(Box::from_raw(p2));
    }
}
