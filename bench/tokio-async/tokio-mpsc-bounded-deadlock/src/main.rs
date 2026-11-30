use tokio::sync::mpsc;

#[tokio::main]
async fn main() {
    let (tx, _rx) = mpsc::channel::<i32>(1);

    let sender = tokio::spawn(async move {
        let _ = tx.send(1).await;
        let _ = tx.send(2).await;
    });

    let _ = sender.await;
    drop(_rx);
}
