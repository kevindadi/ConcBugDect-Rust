use std::sync::Arc;
use tokio::sync::RwLock;

// Extracted repro inspired by tokio-rs/tokio#4246:
// tokio::sync::RwLock is fair/write-preferring: watch_reader holding one read guard
// and acquiring a second read guard deadlocks when watch_sender queues a write lock in between.

async fn watch_reader(shared: Arc<RwLock<u32>>) {
    let r1 = shared.read().await;
    let r2 = shared.read().await;
    std::hint::black_box(*r1 + *r2);
}

async fn watch_sender(shared: Arc<RwLock<u32>>) {
    let mut w = shared.write().await;
    *w += 1;
}

#[tokio::main]
async fn main() {
    let shared = Arc::new(RwLock::new(0u32));
    let h1 = tokio::spawn(watch_reader(Arc::clone(&shared)));
    let h2 = tokio::spawn(watch_sender(shared));
    let _ = h1.await;
    let _ = h2.await;
}
