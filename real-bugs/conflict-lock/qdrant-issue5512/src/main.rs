use parking_lot::{Mutex, RwLock};
use std::sync::Arc;
use std::thread;

// Extracted repro inspired by qdrant/qdrant#5512:
// optimize_segment conditionally selects either seg_a or seg_b before taking
// holder_lock.write(), while delete_by_filter acquires holder_lock.write() then seg_b.lock().
// Probes FN-M1 (first-match-only resource selection in lock modeling).

struct SegmentHolder {
    holder_lock: RwLock<u32>,
    seg_a: Mutex<u32>,
    seg_b: Mutex<u32>,
}

impl SegmentHolder {
    fn new() -> Self {
        Self {
            holder_lock: RwLock::new(0),
            seg_a: Mutex::new(0),
            seg_b: Mutex::new(0),
        }
    }

    fn optimize_segment(&self, use_a: bool) {
        let target = if use_a { &self.seg_a } else { &self.seg_b };
        let mut s = target.lock();
        let mut h = self.holder_lock.write();
        *s += 1;
        *h += 1;
    }

    fn delete_by_filter(&self) {
        let mut h = self.holder_lock.write();
        let mut b = self.seg_b.lock();
        *h += 1;
        *b += 1;
    }
}

fn main() {
    let holder = Arc::new(SegmentHolder::new());
    let h1 = Arc::clone(&holder);
    let h2 = Arc::clone(&holder);
    let use_a = std::env::args().len() > 1;
    let t1 = thread::spawn(move || {
        h1.optimize_segment(use_a);
    });
    let t2 = thread::spawn(move || {
        h2.delete_by_filter();
    });
    let _ = t1.join();
    let _ = t2.join();
}
