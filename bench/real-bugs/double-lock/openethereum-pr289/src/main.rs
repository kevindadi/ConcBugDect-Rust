use parking_lot::Mutex;
use std::sync::Arc;
use std::thread;

#[derive(Default)]
struct Restoration {
    _aborted: bool,
}

enum RestorationStatus {
    Ongoing,
    Failed,
}

struct Service {
    restoration: Mutex<Option<Restoration>>,
    status: Mutex<RestorationStatus>,
}

impl Service {
    fn new() -> Self {
        Self {
            restoration: Mutex::new(Some(Restoration { _aborted: false })),
            status: Mutex::new(RestorationStatus::Ongoing),
        }
    }

    // Reproduces openethereum/openethereum#289 (crates/ethcore/src/snapshot/service.rs):
    // `restoration` lock guard is still held across `match` while Err arm calls `self.restoration.lock()`.
    fn feed_chunk(&self, fail: bool) {
        let restoration = self.restoration.lock();
        if restoration.is_none() {
            return;
        }
        let res: Result<(), &'static str> = if fail { Err("corrupt chunk") } else { Ok(()) };
        match res {
            Ok(()) => {}
            Err(_e) => {
                *self.restoration.lock() = None;
                *self.status.lock() = RestorationStatus::Failed;
            }
        }
    }
}

fn main() {
    let svc = Arc::new(Service::new());
    let s1 = Arc::clone(&svc);
    let t = thread::spawn(move || {
        s1.feed_chunk(true);
    });
    let _ = t.join();
}
