use std::sync::Arc;
use tokio::sync::Mutex;

#[tokio::main]
async fn main() {
    let m1 = Arc::new(Mutex::new(1_i32));
    let m2 = Arc::new(Mutex::new(2_i32));

    let b1_m1 = Arc::clone(&m1);
    let b1_m2 = Arc::clone(&m2);
    let b2_m1 = Arc::clone(&m1);
    let b2_m2 = Arc::clone(&m2);

    tokio::select! {
        _ = async move {
            let g1 = b1_m1.lock().await;
            tokio::task::yield_now().await;
            let g2 = b1_m2.lock().await;
            let _ = *g1 + *g2;
        } => {}
        _ = async move {
            let g2 = b2_m2.lock().await;
            tokio::task::yield_now().await;
            let g1 = b2_m1.lock().await;
            let _ = *g1 + *g2;
        } => {}
    }
}
