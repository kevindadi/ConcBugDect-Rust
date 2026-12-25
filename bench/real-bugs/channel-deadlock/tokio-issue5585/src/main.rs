use tokio::sync::mpsc;

// Extracted repro inspired by tokio-rs/tokio#5585:
// wait_for_shutdown clones `tx` for run_worker but keeps the original `tx` alive
// until after the recv() loop, so the channel never closes and shutdown hangs.

async fn run_worker(tx: mpsc::Sender<u32>) {
    let _ = tx.send(1).await;
}

async fn wait_for_shutdown() {
    let (tx, mut rx) = mpsc::channel::<u32>(4);
    let worker = tokio::spawn(run_worker(tx.clone()));
    let _ = worker.await;
    while let Some(v) = rx.recv().await {
        std::hint::black_box(v);
    }
    drop(tx);
}

#[tokio::main]
async fn main() {
    wait_for_shutdown().await;
}
