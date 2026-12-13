#[tokio::main]
async fn main() {
    let (tx, _rx) = tokio::sync::mpsc::channel::<i32>(1);
    for i in 0..2 {
        let _ = tx.send(i).await;
    }
}
