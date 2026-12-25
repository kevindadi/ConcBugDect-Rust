//! PTA Benchmark: Deep nested field chain exceeding `FIELD_DEPTH_CAP` (depth 10).
//!
//! Probes soundness and precision beyond the default field-path depth cap (`8`).
//! Two sibling leaf mutexes (`leaf_a`, `leaf_b`) live 10 struct fields deep inside
//! a single `Arc<L0>`. Soundness requires `probe_leaf_a1` and `probe_leaf_a2` to
//! alias; full precision beyond depth 8 separates `leaf_a` from `leaf_b`.

use std::sync::{Arc, Mutex};

struct Leaf {
    leaf_a: Mutex<i32>,
    leaf_b: Mutex<i32>,
}
struct L9 { inner: Leaf }
struct L8 { inner: L9 }
struct L7 { inner: L8 }
struct L6 { inner: L7 }
struct L5 { inner: L6 }
struct L4 { inner: L5 }
struct L3 { inner: L4 }
struct L2 { inner: L3 }
struct L1 { inner: L2 }
struct L0 { inner: L1 }

#[inline(never)]
fn probe_leaf_a1(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_leaf_a2(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_leaf_b(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

fn main() {
    let root = Arc::new(L0 {
        inner: L1 {
            inner: L2 {
                inner: L3 {
                    inner: L4 {
                        inner: L5 {
                            inner: L6 {
                                inner: L7 {
                                    inner: L8 {
                                        inner: L9 {
                                            inner: Leaf {
                                                leaf_a: Mutex::new(1),
                                                leaf_b: Mutex::new(2),
                                            },
                                        },
                                    },
                                },
                            },
                        },
                    },
                },
            },
        },
    });
    let alias = Arc::clone(&root);
    probe_leaf_a1(&root.inner.inner.inner.inner.inner.inner.inner.inner.inner.inner.leaf_a);
    probe_leaf_a2(&alias.inner.inner.inner.inner.inner.inner.inner.inner.inner.inner.leaf_a);
    probe_leaf_b(&root.inner.inner.inner.inner.inner.inner.inner.inner.inner.inner.leaf_b);
}
