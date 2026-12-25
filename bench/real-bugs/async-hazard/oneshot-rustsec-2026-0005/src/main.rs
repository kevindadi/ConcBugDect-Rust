use std::time::Duration;

// Exercises oneshot =0.1.11 RUSTSEC-2026-0005:
// Async oneshot::Receiver polled and dropped on cancellation races with sender.
#[tokio::main]
async fn main() {
    let (tx, rx) = oneshot::channel::<u64>();
    let h = tokio::spawn(async move {
        let _ = tx.send(42);
    });

    tokio::select! {
        res = rx => {
            let _ = res;
        }
        _ = tokio::time::sleep(Duration::from_millis(1)) => {}
    }

    let _ = h.await;
}
