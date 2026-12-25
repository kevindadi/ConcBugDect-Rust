//! PTA Benchmark: Shared reference-returning helper over distinct `Box<Mutex<i32>>`.
//!
//! Tests whether a shared getter helper (`borrow_inner`) merges references from
//! distinct callers under `k = 0` and cleanly separates them under `k >= 1`.

use std::sync::Mutex;

struct Wrapper {
    lock: Box<Mutex<i32>>,
}

#[inline(never)]
fn borrow_inner(w: &Wrapper) -> &Mutex<i32> {
    &w.lock
}

#[inline(never)]
fn probe_w1_a(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_w1_b(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_w2(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

fn main() {
    let w1 = Wrapper {
        lock: Box::new(Mutex::new(1)),
    };
    let w2 = Wrapper {
        lock: Box::new(Mutex::new(2)),
    };
    let r1 = borrow_inner(&w1);
    let r2 = borrow_inner(&w2);
    probe_w1_a(&w1.lock);
    probe_w1_b(r1);
    probe_w2(r2);
}
