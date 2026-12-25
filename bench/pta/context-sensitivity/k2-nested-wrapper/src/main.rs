//! PTA Benchmark: 2-CFA nested factory chain (`main -> wrap_mutex -> alloc_mutex`).
//!
//! Both `k = 0` and `k = 1` merge the two allocations because the single
//! call site inside `wrap_mutex` masks the outer call site in `main`.
//! `k >= 2` preserves both call sites and cleanly separates `m1` from `m2`.

use std::sync::{Arc, Mutex};

#[inline(never)]
fn alloc_mutex(init: i32) -> Arc<Mutex<i32>> {
    Arc::new(Mutex::new(init))
}

#[inline(never)]
fn wrap_mutex(init: i32) -> Arc<Mutex<i32>> {
    alloc_mutex(init)
}

#[inline(never)]
fn probe_m1_a(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_m1_b(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_m2(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

fn main() {
    let m1 = wrap_mutex(1);
    let m2 = wrap_mutex(2);
    let m1_alias = Arc::clone(&m1);
    probe_m1_a(&m1);
    probe_m1_b(&m1_alias);
    probe_m2(&m2);
}
