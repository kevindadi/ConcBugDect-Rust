use parking_lot::RwLock;
use std::collections::HashSet;
use std::sync::Arc;
use std::thread;

struct PrivateStateStorage {
    requests: RwLock<Vec<u64>>,
    syncing_hashes: RwLock<HashSet<u64>>,
}

impl PrivateStateStorage {
    fn new() -> Self {
        Self {
            requests: RwLock::new(Vec::new()),
            syncing_hashes: RwLock::new(HashSet::new()),
        }
    }

    // Reproduces openethereum/parity-ethereum#11764 (ethcore/private-tx/src/state_store.rs):
    // add_request acquires `requests.write()` then `syncing_hashes.write()`.
    #[inline(never)]
    fn add_request(&self, hash: u64) {
        let mut requests = self.requests.write();
        requests.push(hash);
        let mut hashes = self.syncing_hashes.write();
        hashes.insert(hash);
    }

    // state_sync_completed acquires `syncing_hashes.write()` then `requests.write()`.
    #[inline(never)]
    fn state_sync_completed(&self, hash: u64) {
        let mut hashes = self.syncing_hashes.write();
        hashes.remove(&hash);
        let mut requests = self.requests.write();
        requests.retain(|&h| h != hash);
    }
}

fn main() {
    let store = Arc::new(PrivateStateStorage::new());
    let s1 = Arc::clone(&store);
    let s2 = Arc::clone(&store);
    let t1 = thread::spawn(move || {
        s1.add_request(42);
    });
    let t2 = thread::spawn(move || {
        s2.state_sync_completed(42);
    });
    let _ = t1.join();
    let _ = t2.join();
}
