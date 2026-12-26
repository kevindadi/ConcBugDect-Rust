//! PTA Soundness Benchmark:
//! 1. By-value struct holding `Arc::clone(&m)` passed to a callee (`bind_callee`
//!    prefix propagation + opaque `Arc` leaf boundary).
//! 2. Regular `FnDef` passed to a generic `F: Fn(&Mutex<i32>)` (`bind_pending_callee`
//!    tuple-argument unpacking for non-closure callees).
//! 3. By-value aggregate passed to a closure via `Fn` trait (`bind_callee`
//!    non-empty argument path composition).

use std::sync::{Arc, Mutex};

struct Holder {
    lock: Arc<Mutex<i32>>,
}

#[inline(never)]
fn probe_m1_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_m1_byval(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_m1_fndef(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

#[inline(never)]
fn probe_m1_closure_byval(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 4;
}

#[inline(never)]
fn probe_m2_isolated(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 5;
}

#[inline(never)]
fn take_holder_byval(h: Holder) {
    probe_m1_byval(&h.lock);
}

#[inline(never)]
fn apply_ref<F: Fn(&Mutex<i32>)>(f: F, m: &Mutex<i32>) {
    f(m);
}

#[inline(never)]
fn apply_holder<F: Fn(Holder)>(f: F, h: Holder) {
    f(h);
}

fn main() {
    let m1 = Arc::new(Mutex::new(1));
    let m2 = Arc::new(Mutex::new(2));

    probe_m1_orig(&m1);
    probe_m2_isolated(&m2);

    // 1. Struct containing `Arc::clone(&m1)` passed by value.
    let h1 = Holder {
        lock: Arc::clone(&m1),
    };
    take_holder_byval(h1);

    // 2. Regular `FnDef` (`probe_m1_fndef`) invoked via generic `F: Fn(&Mutex<i32>)`.
    apply_ref(probe_m1_fndef, &m1);

    // 3. By-value struct `Holder` unpacked from `Fn` tuple arg into a closure.
    let h2 = Holder {
        lock: Arc::clone(&m1),
    };
    let cb = |h: Holder| {
        probe_m1_closure_byval(&h.lock);
    };
    apply_holder(cb, h2);
}
