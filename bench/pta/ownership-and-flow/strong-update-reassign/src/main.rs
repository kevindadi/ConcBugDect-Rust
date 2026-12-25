//! PTA Benchmark: Flow-sensitive strong update on a reassigned local reference.
//!
//! Assigns `r = &m1`, calls `probe_first(r)`, then overwrites `r = &m2` and
//! calls `probe_second(r)`. Flow-insensitive Andersen PTA merges `{m1, m2}`
//! into `r`; a flow-sensitive / SSA-split PTA separates `probe_first` from `m2`
//! and `probe_second` from `m1`.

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
fn probe_first(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

#[inline(never)]
fn probe_second(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 4;
}

fn main() {
    let m1 = Arc::new(Mutex::new(1));
    let m2 = Arc::new(Mutex::new(2));

    probe_m1_orig(&m1);
    probe_m2_orig(&m2);

    let mut r: &Mutex<i32> = &m1;
    probe_first(r);
    r = &m2;
    probe_second(r);
}
