//! PTA Benchmark: Dynamic trait-object (`&dyn Worker`) virtual dispatch.
//!
//! Dispatches `WorkerA` and `WorkerB` through a `&dyn Worker` trait object.
//! Exposes vtable / `Unsize` virtual-dispatch tracking in PTA: resolving
//! `invoke_worker` to `WorkerA::work` / `WorkerB::work` and preserving the
//! captured `Arc<Mutex<i32>>` aliases through `self`.

use std::sync::{Arc, Mutex};

trait Worker {
    fn work(&self);
}

struct WorkerA {
    lock: Arc<Mutex<i32>>,
}

struct WorkerB {
    lock: Arc<Mutex<i32>>,
}

#[inline(never)]
fn probe_a_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_a_virtual(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_b_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

#[inline(never)]
fn probe_b_virtual(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 4;
}

impl Worker for WorkerA {
    #[inline(never)]
    fn work(&self) {
        probe_a_virtual(&self.lock);
    }
}

impl Worker for WorkerB {
    #[inline(never)]
    fn work(&self) {
        probe_b_virtual(&self.lock);
    }
}

#[inline(never)]
fn invoke_a(w: &dyn Worker) {
    w.work();
}

#[inline(never)]
fn invoke_b(w: &dyn Worker) {
    w.work();
}

fn main() {
    let ma = Arc::new(Mutex::new(1));
    let mb = Arc::new(Mutex::new(2));

    let wa = WorkerA { lock: Arc::clone(&ma) };
    let wb = WorkerB { lock: Arc::clone(&mb) };

    probe_a_orig(&ma);
    probe_b_orig(&mb);

    invoke_a(&wa);
    invoke_b(&wb);
}
