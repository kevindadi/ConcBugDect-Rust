use std::sync::Arc;
use tokio::sync::Semaphore;

// Extracted repro inspired by tokio-rs/tokio#6450:
// Two distinct async tasks (avoiding single-instance closure FP-M1) each acquire
// two permits sequentially from a Semaphore initialized with 2 permits.

async fn worker_a(sem: Arc<Semaphore>) {
    let p1 = sem.acquire().await.unwrap();
    let p2 = sem.acquire().await.unwrap();
    drop(p2);
    drop(p1);
}

async fn worker_b(sem: Arc<Semaphore>) {
    let p1 = sem.acquire().await.unwrap();
    let p2 = sem.acquire().await.unwrap();
    drop(p2);
    drop(p1);
}

#[tokio::main]
async fn main() {
    let sem = Arc::new(Semaphore::new(2));
    let h1 = tokio::spawn(worker_a(Arc::clone(&sem)));
    let h2 = tokio::spawn(worker_b(sem));
    let _ = h1.await;
    let _ = h2.await;
}
