use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::Duration;
use tokio::sync::Barrier;

// Extracted repro inspired by tokio-rs/tokio#6493:
// Running a non-cancel-safe Barrier::wait() branch with an atomic state write
// inside tokio::select! leaves peer_worker stranded when the timeout branch wins.

async fn peer_worker(barrier: Arc<Barrier>) {
    let _ = barrier.wait().await;
}

async fn select_with_barrier(barrier: Arc<Barrier>, flag: Arc<AtomicUsize>) {
    tokio::select! {
        _ = async {
            flag.store(1, Ordering::SeqCst);
            let _ = barrier.wait().await;
            flag.store(2, Ordering::SeqCst);
        } => {}
        _ = tokio::time::sleep(Duration::from_millis(1)) => {}
    }
}

#[tokio::main]
async fn main() {
    let barrier = Arc::new(Barrier::new(2));
    let flag = Arc::new(AtomicUsize::new(0));
    let h1 = tokio::spawn(peer_worker(Arc::clone(&barrier)));
    let h2 = tokio::spawn(select_with_barrier(barrier, flag));
    let _ = h1.await;
    let _ = h2.await;
}
