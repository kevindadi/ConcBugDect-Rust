//! PTA Benchmark (Scalability): Wide 3-level callgraph k-CFA scaling stress.
//!
//! Fans out across 3 wrapper layers (`main -> layer_a -> layer_b -> leaf_alloc`)
//! to measure solver/query latency and context-cloning growth at `k = 0, 1, 2`.
//! - `k = 0`: collapses all allocations from `leaf_alloc` into 1 object.
//! - `k = 1`: separates the 2 call sites inside `layer_b` (left vs right).
//! - `k = 2`: separates the 4 `(layer_a site, layer_b site)` combinations.

use std::sync::{Arc, Mutex};

#[inline(never)]
fn leaf_alloc(v: i32) -> Arc<Mutex<i32>> {
    Arc::new(Mutex::new(v))
}

#[inline(never)]
fn layer_b(base: i32) -> (Arc<Mutex<i32>>, Arc<Mutex<i32>>) {
    let left = leaf_alloc(base);
    let right = leaf_alloc(base + 1);
    (left, right)
}

#[inline(never)]
fn layer_a(base: i32) -> ((Arc<Mutex<i32>>, Arc<Mutex<i32>>), (Arc<Mutex<i32>>, Arc<Mutex<i32>>)) {
    let first = layer_b(base);
    let second = layer_b(base + 10);
    (first, second)
}

#[inline(never)]
fn probe_a1_first_left(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_a1_first_left_alias(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_a1_first_right(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

#[inline(never)]
fn probe_a1_second_left(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 4;
}

#[inline(never)]
fn probe_a2_first_left(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 5;
}

fn main() {
    let g1 = layer_a(0);
    let g2 = layer_a(100);
    let g3 = layer_a(200);
    let g4 = layer_a(300);

    let g1_fl_alias = Arc::clone(&g1.0 .0);

    probe_a1_first_left(&g1.0 .0);
    probe_a1_first_left_alias(&g1_fl_alias);
    probe_a1_first_right(&g1.0 .1);
    probe_a1_second_left(&g1.1 .0);
    probe_a2_first_left(&g2.0 .0);

    // Keep extra fanout live so solver builds full context graph.
    let _keep = (g3.0 .0.lock().ok(), g4.1 .1.lock().ok());
}
