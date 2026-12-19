use parking_lot::Mutex;
use std::sync::Arc;
use std::time::Duration;

// Extracted repro inspired by tokio-rs/tokio#5024:
// Holding a parking_lot::Mutex guard directly across an `.await` point.

async fn update_cache(cache: Arc<Mutex<u32>>) {
    let mut guard = cache.lock();
    *guard += 1;
    tokio::time::sleep(Duration::from_millis(1)).await;
    *guard += 1;
}

#[tokio::main]
async fn main() {
    let cache = Arc::new(Mutex::new(0u32));
    let h = tokio::spawn(update_cache(cache));
    let _ = h.await;
}
