use tokio::sync::oneshot;

// Exercises tokio =1.13.0 RUSTSEC-2021-0124 / CVE-2021-45710:
// Sending while Receiver::close() / try_recv() executes triggers a data race on the closed oneshot slot.
#[tokio::main]
async fn main() {
    let (tx, mut rx) = oneshot::channel::<u64>();
    rx.close();

    let h = tokio::spawn(async move {
        let _ = tx.send(7);
    });

    let _ = rx.try_recv();
    let _ = h.await;
}
