use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::Duration;
use tokio::sync::mpsc;

// Extracted repro inspired by tokio-rs/tokio#5684:
// Wrapping a stateful multi-step async read in tokio::time::timeout cancels it
// between the uncommitted atomic increment and recv().await (probes FN-M4).

async fn read_framed_message(counter: Arc<AtomicUsize>, mut rx: mpsc::Receiver<u32>) {
    counter.fetch_add(1, Ordering::SeqCst);
    let _ = rx.recv().await;
    counter.fetch_add(1, Ordering::SeqCst);
}

async fn handle_session(counter: Arc<AtomicUsize>, rx: mpsc::Receiver<u32>) {
    let _ = tokio::time::timeout(
        Duration::from_millis(10),
        read_framed_message(counter, rx),
    )
    .await;
}

async fn send_once(tx: mpsc::Sender<u32>) {
    let _ = tx.send(42).await;
}

#[tokio::main]
async fn main() {
    let counter = Arc::new(AtomicUsize::new(0));
    let (tx, rx) = mpsc::channel::<u32>(1);
    let h_tx = tokio::spawn(send_once(tx));
    let h_sess = tokio::spawn(handle_session(counter, rx));
    let _ = h_tx.await;
    let _ = h_sess.await;
}
