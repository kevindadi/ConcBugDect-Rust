use parking_lot::RwLock;
use std::sync::Arc;
use std::thread;

struct OperationPool {
    attestations: RwLock<Vec<u64>>,
}

impl OperationPool {
    fn new() -> Self {
        Self {
            attestations: RwLock::new(vec![1, 2, 3]),
        }
    }
}

// Reproduces sigp/lighthouse#1241 (beacon_node/operation_pool/src/lib.rs):
// Missing `if ptr::eq(self, other)` guard causes double read-lock when comparing `pool == pool`.
impl PartialEq for OperationPool {
    #[inline(never)]
    fn eq(&self, other: &Self) -> bool {
        *self.attestations.read() == *other.attestations.read()
    }
}

fn main() {
    let pool = Arc::new(OperationPool::new());
    let p1 = Arc::clone(&pool);
    let p2 = Arc::clone(&pool);
    let t1 = thread::spawn(move || {
        let _same = *p1 == *p1;
    });
    let t2 = thread::spawn(move || {
        p2.attestations.write().push(4);
    });
    let _ = t1.join();
    let _ = t2.join();
}
