use tokio::sync::mpsc;

// Extracted repro inspired by vectordotdev/vector#15952:
// sink_loop exits and drops the Receiver on reload error while reload_sink
// continues sending messages over the closed mpsc channel.

async fn sink_loop(mut rx: mpsc::Receiver<u32>) {
    let first = rx.recv().await;
    std::hint::black_box(first);
    drop(rx);
}

async fn reload_sink(tx: mpsc::Sender<u32>) {
    let _ = tx.send(1).await;
    let _ = tx.send(2).await;
}

#[tokio::main]
async fn main() {
    let (tx, rx) = mpsc::channel::<u32>(4);
    let h1 = tokio::spawn(sink_loop(rx));
    let h2 = tokio::spawn(reload_sink(tx));
    let _ = h1.await;
    let _ = h2.await;
}
