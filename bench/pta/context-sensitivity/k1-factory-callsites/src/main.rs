//! PTA Benchmark: 1-CFA factory helper called at two distinct call sites.
//!
//! `k = 0` collapses both allocations inside `make_mutex` into one site;
//! `k >= 1` separates `m1` and `m2` while keeping `m1` and its `Arc::clone`
//! unified.

use std::sync::{Arc, Mutex};

#[inline(never)]
fn make_mutex(init: i32) -> Arc<Mutex<i32>> {
    Arc::new(Mutex::new(init))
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
    let m1 = make_mutex(10);
    let m2 = make_mutex(20);
    let m1_alias = Arc::clone(&m1);
    probe_m1_a(&m1);
    probe_m1_b(&m1_alias);
    probe_m2(&m2);
}
