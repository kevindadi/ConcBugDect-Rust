use std::sync::{Arc, Barrier};
use std::thread;

// Extracted repro inspired by rust-lang/rust#2873:
// Both threads synchronize at phase 1 of a 2-party Barrier; phase_worker_b may
// return early before phase 2, leaving phase_worker_a permanently blocked.
// Probes FN-M2 (single-phase Barrier model never resets after phase 1).

fn phase_worker_a(barrier: Arc<Barrier>) {
    barrier.wait();
    barrier.wait();
}

fn phase_worker_b(barrier: Arc<Barrier>, early_exit: bool) {
    barrier.wait();
    if early_exit {
        return;
    }
    barrier.wait();
}

fn main() {
    let barrier = Arc::new(Barrier::new(2));
    let early_exit = std::env::args().len() > 1;
    let b1 = Arc::clone(&barrier);
    let t1 = thread::spawn(move || phase_worker_a(b1));
    let t2 = thread::spawn(move || phase_worker_b(barrier, early_exit));
    let _ = t1.join();
    let _ = t2.join();
}
