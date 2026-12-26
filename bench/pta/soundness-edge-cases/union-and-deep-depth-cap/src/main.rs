//! PTA Soundness Benchmark:
//! 1. `MaybeUninit<Arc<Mutex<i32>>>` (a Rust `union`) initialized, moved by value,
//!    and read back.
//! 2. 17-level deep nested struct exceeding `FIELD_DEPTH_CAP = 16`, comparing
//!    single-shot `&root.f0...f16` vs two-step `let mid = &root.f0...f14; &mid.f15.f16`
//!    to verify projection associativity at the depth cap.

use std::mem::MaybeUninit;
use std::sync::{Arc, Mutex};

struct Leaf {
    lock_a: Mutex<i32>,
    lock_b: Mutex<i32>,
}
struct N16 { inner: Leaf }
struct N15 { inner: N16 }
struct N14 { inner: N15 }
struct N13 { inner: N14 }
struct N12 { inner: N13 }
struct N11 { inner: N12 }
struct N10 { inner: N11 }
struct N09 { inner: N10 }
struct N08 { inner: N09 }
struct N07 { inner: N08 }
struct N06 { inner: N07 }
struct N05 { inner: N06 }
struct N04 { inner: N05 }
struct N03 { inner: N04 }
struct N02 { inner: N03 }
struct N01 { inner: N02 }
struct N00 { inner: N01 }

#[inline(never)]
fn probe_deep_oneshot(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_deep_twostep(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_union_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

#[inline(never)]
fn probe_union_moved(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 4;
}

#[inline(never)]
fn probe_isolated(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 5;
}

union PtrUnion {
    as_a: *mut i32,
    as_b: *mut i32,
}

#[inline(never)]
fn probe_union_ptr_orig(p: *mut i32) {
    unsafe {
        *p = 1;
    }
}

#[inline(never)]
fn probe_union_ptr_punned(p: *mut i32) {
    unsafe {
        *p = 2;
    }
}

#[inline(never)]
fn probe_union_ptr_other(p: *mut i32) {
    unsafe {
        *p = 3;
    }
}

#[inline(never)]
fn take_maybe_uninit(u: MaybeUninit<Arc<Mutex<i32>>>) -> Arc<Mutex<i32>> {
    unsafe { u.assume_init() }
}

fn main() {
    // 1. 17-level deep chain exceeding FIELD_DEPTH_CAP = 16.
    let root = Arc::new(N00 {
        inner: N01 {
            inner: N02 {
                inner: N03 {
                    inner: N04 {
                        inner: N05 {
                            inner: N06 {
                                inner: N07 {
                                    inner: N08 {
                                        inner: N09 {
                                            inner: N10 {
                                                inner: N11 {
                                                    inner: N12 {
                                                        inner: N13 {
                                                            inner: N14 {
                                                                inner: N15 {
                                                                    inner: N16 {
                                                                        inner: Leaf {
                                                                            lock_a: Mutex::new(1),
                                                                            lock_b: Mutex::new(2),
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
                                },
                            },
                        },
                    },
                },
            },
        },
    });
    let alias = Arc::clone(&root);
    // Single-shot 18-step projection (exceeds 16 in one Offset).
    probe_deep_oneshot(
        &root
            .inner
            .inner
            .inner
            .inner
            .inner
            .inner
            .inner
            .inner
            .inner
            .inner
            .inner
            .inner
            .inner
            .inner
            .inner
            .inner
            .inner
            .lock_a,
    );
    // Two-step projection: 15 fields, then +3 fields (crosses 16 incrementally).
    let mid: &N15 = &alias
        .inner
        .inner
        .inner
        .inner
        .inner
        .inner
        .inner
        .inner
        .inner
        .inner
        .inner
        .inner
        .inner
        .inner
        .inner;
    probe_deep_twostep(&mid.inner.inner.lock_a);

    // 2. `MaybeUninit` (union) written, moved by value across a call, and read back.
    let mu = Arc::new(Mutex::new(10));
    let iso = Arc::new(Mutex::new(20));
    probe_union_orig(&mu);
    probe_isolated(&iso);

    let mut slot: MaybeUninit<Arc<Mutex<i32>>> = MaybeUninit::uninit();
    slot.write(Arc::clone(&mu));
    let extracted = take_maybe_uninit(slot);
    probe_union_moved(&extracted);

    // 3. Explicit Rust `union` field aliasing (`u.as_a = p1`, move by value, read `u2.as_b`).
    let p1 = Box::into_raw(Box::new(100i32));
    let p2 = Box::into_raw(Box::new(200i32));
    probe_union_ptr_orig(p1);
    probe_union_ptr_other(p2);
    let u = PtrUnion { as_a: p1 };
    let u_moved = u;
    let punned = unsafe { u_moved.as_b };
    probe_union_ptr_punned(punned);
    unsafe {
        drop(Box::from_raw(p1));
        drop(Box::from_raw(p2));
    }
}
