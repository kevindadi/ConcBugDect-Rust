use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::thread;

struct MetricsLogger {
    is_initialized: AtomicBool,
}

impl MetricsLogger {
    fn new() -> Self {
        Self {
            is_initialized: AtomicBool::new(false),
        }
    }

    // Reproduces firecracker-microvm/firecracker#2486 (src/logger/src/metrics.rs):
    // Concurrent threads load `is_initialized`, initialize/write, then store `true` without CAS.
    #[inline(never)]
    fn init(&self) -> bool {
        if self.is_initialized.load(Ordering::Relaxed) {
            return false;
        }
        self.is_initialized.store(true, Ordering::Relaxed);
        true
    }
}

fn main() {
    let logger = Arc::new(MetricsLogger::new());
    let l1 = Arc::clone(&logger);
    let l2 = Arc::clone(&logger);

    let t1 = thread::spawn(move || {
        let _ = l1.init();
    });
    let t2 = thread::spawn(move || {
        let _ = l2.init();
    });

    let _ = t1.join();
    let _ = t2.join();
}
