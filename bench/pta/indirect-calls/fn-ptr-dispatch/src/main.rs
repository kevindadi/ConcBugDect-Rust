//! PTA Benchmark: Function-pointer indirect dispatch & callee/alias precision.
//!
//! Tests whether PTA resolves `fp_a` exclusively to `target_a` and `fp_b`
//! exclusively to `target_b` (never `target_dead`), and propagates lock
//! aliases cleanly across the indirect calls.

use std::sync::{Arc, Mutex};

#[inline(never)]
fn probe_m1_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_m2_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn target_a(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 10;
}

#[inline(never)]
fn target_b(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 20;
}

#[inline(never)]
#[allow(dead_code)]
fn target_dead(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 99;
}

#[inline(never)]
fn dispatch_a(f: fn(&Mutex<i32>), m: &Mutex<i32>) {
    f(m);
}

#[inline(never)]
fn dispatch_b(f: fn(&Mutex<i32>), m: &Mutex<i32>) {
    f(m);
}

fn main() {
    let m1 = Arc::new(Mutex::new(1));
    let m2 = Arc::new(Mutex::new(2));

    probe_m1_orig(&m1);
    probe_m2_orig(&m2);

    let fp_a: fn(&Mutex<i32>) = target_a;
    let fp_b: fn(&Mutex<i32>) = target_b;

    dispatch_a(fp_a, &m1);
    dispatch_b(fp_b, &m2);
}
