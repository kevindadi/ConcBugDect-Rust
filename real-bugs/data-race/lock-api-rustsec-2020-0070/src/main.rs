use lock_api::{GuardSend, Mutex, MutexGuard, RawMutex};
use std::cell::Cell;
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;

struct SimpleRawMutex(AtomicBool);

unsafe impl RawMutex for SimpleRawMutex {
    const INIT: Self = Self(AtomicBool::new(false));
    type GuardMarker = GuardSend;

    fn lock(&self) {
        while self
            .0
            .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {}
    }

    fn try_lock(&self) -> bool {
        self.0
            .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_ok()
    }

    unsafe fn unlock(&self) {
        self.0.store(false, Ordering::Release);
    }
}

// Exercises lock_api =0.4.1 RUSTSEC-2020-0070 / CVE-2020-35910:
// MappedMutexGuard implements Send without requiring T: Send, letting !Send Rc<Cell<u64>>
// cross threads and cause concurrent non-atomic Rc refcount + Cell mutation.
fn main() {
    let rc = Rc::new(Cell::new(0_u64));
    let mut alias_rc = Some(Rc::clone(&rc));
    let m: Mutex<SimpleRawMutex, Option<Rc<Cell<u64>>>> = Mutex::new(None);
    let mapped = MutexGuard::map(m.lock(), |slot| {
        *slot = alias_rc.take();
        slot.as_mut().unwrap()
    });

    thread::scope(|s| {
        s.spawn(move || {
            let cloned = Rc::clone(&*mapped);
            cloned.set(1);
        });
        let cloned2 = Rc::clone(&rc);
        cloned2.set(2);
    });
}
