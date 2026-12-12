use std::sync::Arc;
use tokio::sync::{Mutex, Notify};

#[tokio::main]
async fn main() {
    let mtx = Arc::new(Mutex::new(0_i32));
    let notify = Arc::new(Notify::new());

    let m_branch = Arc::clone(&mtx);
    let n_branch = Arc::clone(&notify);

    tokio::select! {
        _ = async move {
            let mut g = m_branch.lock().await;
            *g += 1;
            n_branch.notified().await;
        } => {}
        _ = async {
            tokio::task::yield_now().await;
        } => {}
    }

    // Losing branch was cancelled while parked at `notified().await`, so its
    // `MutexGuard` was dropped cleanly and `mtx` is available here.
    let g_after = mtx.lock().await;
    let _ = *g_after;
}
