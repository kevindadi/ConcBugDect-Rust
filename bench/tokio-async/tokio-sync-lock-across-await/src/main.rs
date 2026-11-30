use std::sync::Arc;
use parking_lot::Mutex;

#[tokio::main]
async fn main() {
    let lock = Arc::new(Mutex::new(0_i32));
    let l1 = Arc::clone(&lock);
    let h = tokio::spawn(async move {
        let mut guard = l1.lock();
        *guard += 1;
        tokio::task::yield_now().await;
        *guard += 1;
    });
    let _ = h.await;
}
