use std::sync::Arc;
use tokio::sync::Semaphore;

// Faithful repro of tokio-rs/tokio#6450 (fair FIFO Semaphore permit deadlock):
// `worker_a` holds 1 of 2 permits and later requests 1 more permit while
// `worker_b` concurrently requests 2 permits via `acquire_many(2)`. Under
// Tokio's strict FIFO waiter queue, `worker_b` queues ahead of `worker_a`'s
// second `acquire()`, blocking `worker_a` even though 1 permit is free.

async fn worker_a(sem: Arc<Semaphore>) {
    let p1 = sem.acquire().await.unwrap();
    let p2 = sem.acquire().await.unwrap();
    drop(p2);
    drop(p1);
}

async fn worker_b(sem: Arc<Semaphore>) {
    let p = sem.acquire_many(2).await.unwrap();
    drop(p);
}

#[tokio::main]
async fn main() {
    let sem = Arc::new(Semaphore::new(2));
    let h1 = tokio::spawn(worker_a(Arc::clone(&sem)));
    let h2 = tokio::spawn(worker_b(sem));
    let _ = h1.await;
    let _ = h2.await;
}
