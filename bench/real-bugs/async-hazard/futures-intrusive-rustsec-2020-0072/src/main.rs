use futures_intrusive::sync::Mutex;
use std::cell::Cell;
use std::thread;

// Exercises futures-intrusive =0.3.1 RUSTSEC-2020-0072 / CVE-2020-35915:
// GenericMutexGuard<Cell<u64>> implements Sync without T: Sync, allowing concurrent mutation.
fn main() {
    let m = Mutex::new(Cell::new(0_u64), true);
    if let Some(guard) = m.try_lock() {
        thread::scope(|s| {
            s.spawn(|| {
                guard.set(1);
            });
            s.spawn(|| {
                guard.set(2);
            });
        });
    };
}
