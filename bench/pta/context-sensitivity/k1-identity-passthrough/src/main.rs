//! PTA Benchmark: Context-sensitive identity/passthrough helper (`k = 0` vs `k >= 1`).
//!
//! Passes two distinct `Arc<Mutex<i32>>` allocations through the same
//! monomorphic `passthrough` helper. Under `k = 0`, return-value flow merges
//! both inputs; under `k >= 1`, each call site retains its own pointee.

use std::sync::{Arc, Mutex};

#[inline(never)]
fn passthrough(m: Arc<Mutex<i32>>) -> Arc<Mutex<i32>> {
    m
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
    let m1 = Arc::new(Mutex::new(1));
    let m2 = Arc::new(Mutex::new(2));
    let r1 = passthrough(Arc::clone(&m1));
    let r2 = passthrough(Arc::clone(&m2));
    probe_m1_a(&m1);
    probe_m1_b(&r1);
    probe_m2(&r2);
}
