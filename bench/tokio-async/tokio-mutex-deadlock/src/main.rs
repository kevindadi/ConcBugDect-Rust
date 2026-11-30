use std::sync::Arc;
use tokio::sync::Mutex;

#[tokio::main]
async fn main() {
    let m1 = Arc::new(Mutex::new(1));
    let m2 = Arc::new(Mutex::new(2));

    let t1_m1 = Arc::clone(&m1);
    let t1_m2 = Arc::clone(&m2);
    let h1 = tokio::spawn(async move {
        let g1 = t1_m1.lock().await;
        tokio::task::yield_now().await;
        let g2 = t1_m2.lock().await;
        let _ = *g1 + *g2;
    });

    let t2_m1 = Arc::clone(&m1);
    let t2_m2 = Arc::clone(&m2);
    let h2 = tokio::spawn(async move {
        let g2 = t2_m2.lock().await;
        tokio::task::yield_now().await;
        let g1 = t2_m1.lock().await;
        let _ = *g1 + *g2;
    });

    let _ = tokio::join!(h1, h2);
}
