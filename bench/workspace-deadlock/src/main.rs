use std::sync::Arc;
use std::thread;
use ws_store::DualStore;

fn main() {
    let store = Arc::new(DualStore::new());
    let s1 = Arc::clone(&store);
    let t1 = thread::spawn(move || {
        let _ = s1.lock_ab();
    });
    let s2 = Arc::clone(&store);
    let t2 = thread::spawn(move || {
        let _ = s2.lock_ba();
    });
    let _ = t1.join();
    let _ = t2.join();
}
