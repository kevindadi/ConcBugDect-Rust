//! PTA Benchmark: Constant-indexed fixed-size array elements (`arr[0]` vs `arr[1]`).
//!
//! Soundness requires `probe_idx0_a` and `probe_idx0_b` to alias.
//! Constant-index precision separates `arr[0]` from `arr[1]`; collapsing all
//! array projections into a single `ProjElem::Index` merges them.

use std::sync::Mutex;

#[inline(never)]
fn probe_idx0_a(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_idx0_b(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_idx1(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

fn main() {
    let arr = [Mutex::new(1), Mutex::new(2)];
    probe_idx0_a(&arr[0]);
    probe_idx0_b(&arr[0]);
    probe_idx1(&arr[1]);
}
