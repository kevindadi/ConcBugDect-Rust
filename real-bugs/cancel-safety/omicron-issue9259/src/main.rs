use std::sync::Arc;
use std::time::Duration;
use tokio::sync::{mpsc, Mutex};

// Extracted repro inspired by oxidecomputer/omicron#9259 (RFD 609 Futurelock):
// process_request races commit_step against a timer inside tokio::select!.
// commit_step acquires an async Mutex and awaits a bounded mpsc::send(), so
// cancellation mid-protocol leaves state mutated or stalls progress (probes FN-M5).

async fn commit_step(state: Arc<Mutex<u32>>, tx: mpsc::Sender<u32>) {
    let mut g = state.lock().await;
    *g += 1;
    let _ = tx.send(*g).await;
}

async fn process_request(state: Arc<Mutex<u32>>, tx: mpsc::Sender<u32>) {
    tokio::select! {
        _ = commit_step(state, tx) => {}
        _ = tokio::time::sleep(Duration::from_millis(1)) => {}
    }
}

async fn drain_rx(mut rx: mpsc::Receiver<u32>) {
    let _ = rx.recv().await;
}

#[tokio::main]
async fn main() {
    let state = Arc::new(Mutex::new(0u32));
    let (tx, rx) = mpsc::channel::<u32>(1);
    let h_rx = tokio::spawn(drain_rx(rx));
    let h_req = tokio::spawn(process_request(state, tx));
    let _ = h_req.await;
    let _ = h_rx.await;
}
