use crossbeam_deque::{Steal, Worker};
use std::thread;

// Exercises crossbeam-deque pre-fix rev 25f569c06414 (RUSTSEC-2021-0093 / CVE-2021-32810).
fn main() {
    let w = Worker::new_fifo();
    let s1 = w.stealer();
    let s2 = w.stealer();

    w.push(1_u64);
    w.push(2_u64);
    w.push(3_u64);

    let t1 = thread::spawn(move || {
        let local = Worker::new_fifo();
        if let Steal::Success(v) = s1.steal_batch_and_pop(&local) {
            let _ = v;
        }
        let _ = local.pop();
    });

    let t2 = thread::spawn(move || {
        let _ = s2.steal();
    });

    let _ = w.pop();
    let _ = t1.join();
    let _ = t2.join();
}
