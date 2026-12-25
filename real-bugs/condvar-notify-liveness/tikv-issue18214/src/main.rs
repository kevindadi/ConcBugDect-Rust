use std::sync::{Arc, Condvar, Mutex};
use std::thread;

// Extracted repro inspired by tikv/tikv#18214:
// `on_region_done` signals the Condvar without acquiring the `current_tasks`
// Mutex, allowing `notify_one()` to fire before `gc_a_round` parks in
// `cvar.wait(guard)` (lost wakeup -> permanent hang).

fn on_region_done(pair: Arc<(Mutex<usize>, Condvar)>) {
    let (_, cvar) = &*pair;
    cvar.notify_one();
}

fn gc_a_round(pair: Arc<(Mutex<usize>, Condvar)>) {
    let cb_pair = Arc::clone(&pair);
    let cb = thread::spawn(move || {
        on_region_done(cb_pair);
    });
    let (lock, cvar) = &*pair;
    let guard = lock.lock().unwrap();
    let guard = cvar.wait(guard).unwrap();
    drop(guard);
    let _ = cb.join();
}

fn main() {
    let pair = Arc::new((Mutex::new(1usize), Condvar::new()));
    let worker_pair = Arc::clone(&pair);
    let t = thread::spawn(move || {
        gc_a_round(worker_pair);
    });
    let _ = t.join();
}
