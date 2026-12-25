//! PTA Benchmark: `Result`/`Option` wrapping and `.unwrap()` forwarding.
//!
//! Verifies that `Arc<Mutex<i32>>` values wrapped in `Result::Ok` /
//! `Option::Some` and extracted through `.unwrap()` keep their true alias
//! relationships without merging distinct `Result` and `Option` payloads.

use std::sync::{Arc, Mutex};

#[inline(never)]
fn wrap_ok(m: Arc<Mutex<i32>>) -> Result<Arc<Mutex<i32>>, &'static str> {
    Ok(m)
}

#[inline(never)]
fn wrap_some(m: Arc<Mutex<i32>>) -> Option<Arc<Mutex<i32>>> {
    Some(m)
}

#[inline(never)]
fn probe_res_a1(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_res_a2(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_opt_b1(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

#[inline(never)]
fn probe_opt_b2(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 4;
}

fn main() {
    let ma = Arc::new(Mutex::new(1));
    let mb = Arc::new(Mutex::new(2));

    let ua = wrap_ok(Arc::clone(&ma)).unwrap();
    let ub = wrap_some(Arc::clone(&mb)).unwrap();

    probe_res_a1(&ma);
    probe_res_a2(&ua);
    probe_opt_b1(&mb);
    probe_opt_b2(&ub);
}
