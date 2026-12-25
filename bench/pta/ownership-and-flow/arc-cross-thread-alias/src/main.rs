//! PTA Benchmark: `Arc::clone` and closure-capture alias flow across OS threads.
//!
//! Verifies that an `Arc<Mutex<i32>>` moved into two `std::thread::spawn`
//! closures aliases across the main thread and both worker threads, while an
//! independent `Arc<Mutex<i32>>` stays disjoint.

use std::sync::{Arc, Mutex};
use std::thread;

#[inline(never)]
fn probe_shared_main(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_shared_t1(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_shared_t2(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

#[inline(never)]
fn probe_isolated(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 4;
}

fn main() {
    let shared = Arc::new(Mutex::new(0));
    let isolated = Arc::new(Mutex::new(100));

    let s1 = Arc::clone(&shared);
    let s2 = Arc::clone(&shared);

    let h1 = thread::spawn(move || {
        probe_shared_t1(&s1);
    });
    let h2 = thread::spawn(move || {
        probe_shared_t2(&s2);
    });

    probe_shared_main(&shared);
    probe_isolated(&isolated);

    let _ = h1.join();
    let _ = h2.join();
}
