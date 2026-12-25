use std::sync::{Arc, Mutex};
use std::thread;

// Extracted repro inspired by tikv/tikv#4686:
// On panic unwind, UnwindFlusher::drop runs while `guard` is still held and
// attempts to re-lock the same Mutex. The normal return path forgets `flusher`
// so the re-entrant lock exists strictly on the unwind/cleanup edge.

struct UnwindFlusher {
    lock: Arc<Mutex<u32>>,
}

impl Drop for UnwindFlusher {
    fn drop(&mut self) {
        let mut g = self.lock.lock().unwrap();
        *g += 10;
    }
}

fn flush_with_guard(lock: Arc<Mutex<u32>>, should_fail: bool) {
    let mut guard = lock.lock().unwrap();
    let flusher = UnwindFlusher {
        lock: Arc::clone(&lock),
    };
    if should_fail {
        panic!("flush failed");
    }
    std::mem::forget(flusher);
    *guard += 1;
    drop(guard);
}

fn main() {
    let lock = Arc::new(Mutex::new(0u32));
    let worker_lock = Arc::clone(&lock);
    let should_fail = std::env::args().len() > 1;
    let t = thread::spawn(move || {
        flush_with_guard(worker_lock, should_fail);
    });
    let _ = t.join();
}
