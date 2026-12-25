use std::time::Duration;

// Extracted repro inspired by tokio-rs/tokio#7892:
// Calling a blocking OS call (`std::thread::sleep`) directly on a Tokio worker thread.

async fn run_async_job() {
    std::thread::sleep(Duration::from_millis(5));
    tokio::task::yield_now().await;
}

#[tokio::main]
async fn main() {
    let h = tokio::spawn(run_async_job());
    let _ = h.await;
}
