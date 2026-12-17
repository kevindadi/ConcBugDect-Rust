use spin::RwLock;
use std::sync::Arc;
use std::thread;

// Exercises spin =0.5.0 RUSTSEC-2019-0013 / CVE-2019-16137 (`RwLockWriteGuard::drop` uses Relaxed).
fn main() {
    let lock = Arc::new(RwLock::new(0_u64));
    let l1 = Arc::clone(&lock);
    let l2 = Arc::clone(&lock);

    let t1 = thread::spawn(move || {
        let mut g = l1.write();
        *g += 1;
    });
    let t2 = thread::spawn(move || {
        let mut g = l2.write();
        *g += 2;
    });

    let _ = t1.join();
    let _ = t2.join();
}
