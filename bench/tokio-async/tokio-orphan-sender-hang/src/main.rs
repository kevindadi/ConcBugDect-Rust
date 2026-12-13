use tokio::sync::mpsc;

#[tokio::main]
async fn main() {
    let (tx, mut rx) = mpsc::channel::<i32>(4);
    let tx_worker = tx.clone();

    let worker = tokio::spawn(async move {
        let _ = tx_worker.send(1).await;
    });

    let _ = worker.await;
    // Bug: `tx` is still live in `main`, so `rx.recv().await` never yields `None`!
    while let Some(_msg) = rx.recv().await {}
    drop(tx);
}
