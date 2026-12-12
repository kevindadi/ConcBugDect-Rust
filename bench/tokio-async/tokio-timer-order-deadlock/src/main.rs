use std::sync::Arc;
use std::time::Duration;
use tokio::sync::Mutex;

#[tokio::main]
async fn main() {
    let m1 = Arc::new(Mutex::new(1i32));
    let m2 = Arc::new(Mutex::new(2i32));

    let m1_a = Arc::clone(&m1);
    let m2_a = Arc::clone(&m2);
    let h1 = tokio::spawn(async move {
        let mut iv = tokio::time::interval(Duration::from_millis(50));
        iv.tick().await;
        let g1 = m1_a.lock().await;
        iv.tick().await;
        let g2 = m2_a.lock().await;
        drop(g2);
        drop(g1);
    });

    let m1_b = Arc::clone(&m1);
    let m2_b = Arc::clone(&m2);
    let h2 = tokio::spawn(async move {
        tokio::time::sleep(Duration::from_millis(20)).await;
        let g2 = m2_b.lock().await;
        let g1 = m1_b.lock().await;
        drop(g1);
        drop(g2);
    });

    let _ = h1.await;
    let _ = h2.await;
}
