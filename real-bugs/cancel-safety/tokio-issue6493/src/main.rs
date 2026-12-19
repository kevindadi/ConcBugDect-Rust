use std::sync::Arc;
use std::time::Duration;
use tokio::sync::Barrier;

// Extracted repro inspired by tokio-rs/tokio#6493:
// Running a non-cancel-safe Barrier::wait() branch inside tokio::select!
// leaves peer_worker stranded when the timeout branch wins.

async fn peer_worker(barrier: Arc<Barrier>) {
    let _ = barrier.wait().await;
}

async fn select_with_barrier(barrier: Arc<Barrier>) {
    tokio::select! {
        _ = barrier.wait() => {}
        _ = tokio::time::sleep(Duration::from_millis(1)) => {}
    }
}

#[tokio::main]
async fn main() {
    let barrier = Arc::new(Barrier::new(2));
    let h1 = tokio::spawn(peer_worker(Arc::clone(&barrier)));
    let h2 = tokio::spawn(select_with_barrier(barrier));
    let _ = h1.await;
    let _ = h2.await;
}
