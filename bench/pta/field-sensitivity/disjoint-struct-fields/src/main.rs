//! PTA Benchmark: Disjoint struct fields (`Pair.a` vs `Pair.b`).
//!
//! Verifies field-sensitive separation of sibling fields within the same
//! heap-allocated struct (`Arc<Pair>`) while preserving must-aliasing of
//! the same field across `Arc::clone` and shared references.

use std::sync::{Arc, Mutex};

struct Pair {
    a: Mutex<i32>,
    b: Mutex<i32>,
}

#[inline(never)]
fn probe_a1(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_a2(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_b1(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

#[inline(never)]
fn use_pair_ref(p: &Pair) {
    probe_a1(&p.a);
    probe_b1(&p.b);
}

#[inline(never)]
fn use_pair_arc(p: Arc<Pair>) {
    probe_a2(&p.a);
}

fn main() {
    let pair = Arc::new(Pair {
        a: Mutex::new(0),
        b: Mutex::new(0),
    });
    let pair_clone = Arc::clone(&pair);
    use_pair_ref(&pair);
    use_pair_arc(pair_clone);
}
