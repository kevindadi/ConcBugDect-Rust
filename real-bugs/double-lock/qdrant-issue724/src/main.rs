use parking_lot::RwLock;
use std::collections::HashSet;
use std::sync::Arc;
use std::thread;

struct ProxySegment {
    deleted_points: Arc<RwLock<HashSet<u64>>>,
}

impl ProxySegment {
    fn new() -> Self {
        let mut s = HashSet::new();
        s.insert(1);
        Self {
            deleted_points: Arc::new(RwLock::new(s)),
        }
    }

    #[inline(never)]
    fn add_deleted_points_condition_to_filter(&self, key: u64) -> bool {
        let deleted = self.deleted_points.read();
        deleted.contains(&key)
    }

    // Reproduces qdrant/qdrant#724: search() acquires deleted_points.read() and
    // calls add_deleted_points_condition_to_filter() which re-acquires read().
    // A concurrent write() deadlocks via write-preferring RwLock starvation/sandwiching.
    #[inline(never)]
    fn search(&self, key: u64) -> bool {
        let guard = self.deleted_points.read();
        let nested = self.add_deleted_points_condition_to_filter(key);
        !guard.is_empty() && nested
    }

    #[inline(never)]
    fn mark_deleted(&self, key: u64) {
        self.deleted_points.write().insert(key);
    }
}

fn main() {
    let seg = Arc::new(ProxySegment::new());
    let s1 = Arc::clone(&seg);
    let s2 = Arc::clone(&seg);
    let r = thread::spawn(move || {
        let _ = s1.search(1);
    });
    let w = thread::spawn(move || {
        s2.mark_deleted(2);
    });
    let _ = r.join();
    let _ = w.join();
}
