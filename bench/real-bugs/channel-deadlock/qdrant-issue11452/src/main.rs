use std::sync::Arc;
use tokio::sync::{mpsc, RwLock};

// Extracted repro inspired by qdrant/qdrant#11452:
// append_and_dispatch holds update_lock.read() while sending onto a full bounded
// update channel; drain_worker acquires update_lock.write() before receiving from
// that channel, forming a lock + bounded-channel deadlock cycle.

async fn append_and_dispatch(update_lock: Arc<RwLock<u32>>, tx: mpsc::Sender<u32>) {
    let _r = update_lock.read().await;
    let _ = tx.send(1).await;
    let _ = tx.send(2).await;
}

async fn drain_worker(update_lock: Arc<RwLock<u32>>, mut rx: mpsc::Receiver<u32>) {
    let mut w = update_lock.write().await;
    if let Some(v) = rx.recv().await {
        *w += v;
    }
}

#[tokio::main]
async fn main() {
    let update_lock = Arc::new(RwLock::new(0u32));
    let (tx, rx) = mpsc::channel::<u32>(1);
    let h1 = tokio::spawn(append_and_dispatch(Arc::clone(&update_lock), tx));
    let h2 = tokio::spawn(drain_worker(update_lock, rx));
    let _ = h1.await;
    let _ = h2.await;
}
