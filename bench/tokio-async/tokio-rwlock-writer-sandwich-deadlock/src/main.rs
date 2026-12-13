use std::sync::Arc;
use tokio::sync::RwLock;

#[tokio::main]
async fn main() {
    let rw = Arc::new(RwLock::new(0i32));

    let rw1 = Arc::clone(&rw);
    let h1 = tokio::spawn(async move {
        let _r1 = rw1.read().await;
        let rw3 = Arc::clone(&rw1);
        let h3 = tokio::spawn(async move {
            let _r3 = rw3.read().await;
        });
        let _ = h3.await;
    });

    let rw2 = Arc::clone(&rw);
    let h2 = tokio::spawn(async move {
        let _w = rw2.write().await;
    });

    let _ = h1.await;
    let _ = h2.await;
}
