//! PTA Benchmark: Loop-allocated summary object vs outside-loop singleton.
//!
//! Verifies that a heap allocation inside a loop is classified as a summary
//! allocation while a sibling allocation outside the loop remains a precise
//! singleton and does not alias the loop allocation.

use std::hint::black_box;
use std::sync::{Arc, Mutex};

#[inline(never)]
fn probe_in_loop(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_singleton(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

fn main() {
    let singleton = Arc::new(Mutex::new(0));
    probe_singleton(&singleton);

    let n = black_box(3usize);
    for i in 0..n {
        let loop_m = Arc::new(Mutex::new(i as i32));
        probe_in_loop(&loop_m);
    }
}
