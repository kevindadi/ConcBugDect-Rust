use std::sync::Mutex;
use std::time::Duration;

// Extracted repro inspired by tokio-rs/axum#438:
// Holding a std::sync::MutexGuard obtained via `.lock().unwrap()` across an `.await`.
// Run with `tokio::join!` so the `!Send` future compiles cleanly while preserving
// the coroutine-saved MutexGuard across the yield point. Probes FN-F1.

async fn handle_request(state: &Mutex<u32>) {
    let mut guard = state.lock().unwrap();
    *guard += 1;
    tokio::time::sleep(Duration::from_millis(1)).await;
    *guard += 1;
}

#[tokio::main]
async fn main() {
    let state = Mutex::new(0u32);
    let _ = tokio::join!(handle_request(&state), handle_request(&state));
}
