use std::sync::{Arc, Condvar, Mutex};
use std::thread;

// Extracted repro inspired by tikv/tikv#18214:
// gc_a_round holds the `current_tasks` Mutex while scheduling and waiting for
// region GC completion; on_region_done needs that same Mutex to decrement the
// counter and notify the Condvar, resulting in a deadlock.

fn on_region_done(pair: Arc<(Mutex<usize>, Condvar)>) {
    let (lock, cvar) = &*pair;
    let mut current_tasks = lock.lock().unwrap();
    if *current_tasks > 0 {
        *current_tasks -= 1;
    }
    cvar.notify_one();
}

fn gc_a_round(pair: Arc<(Mutex<usize>, Condvar)>) {
    let (lock, cvar) = &*pair;
    let mut current_tasks = lock.lock().unwrap();
    let cb_pair = Arc::clone(&pair);
    let cb = thread::spawn(move || {
        on_region_done(cb_pair);
    });
    let _ = cb.join();
    if *current_tasks > 0 {
        current_tasks = cvar.wait(current_tasks).unwrap();
    }
    std::hint::black_box(*current_tasks);
}

fn main() {
    let pair = Arc::new((Mutex::new(1usize), Condvar::new()));
    let worker_pair = Arc::clone(&pair);
    let t = thread::spawn(move || {
        gc_a_round(worker_pair);
    });
    let _ = t.join();
}
