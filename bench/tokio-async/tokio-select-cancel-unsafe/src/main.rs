use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use tokio::sync::Notify;

#[tokio::main]
async fn main() {
    let state = Arc::new(AtomicUsize::new(0));
    let notify = Arc::new(Notify::new());

    let s_branch = Arc::clone(&state);
    let n_branch = Arc::clone(&notify);

    tokio::select! {
        _ = async move {
            // Uncommitted partial state write before suspending on `.await`:
            // if the sibling branch wins first, this in-progress state update is lost.
            s_branch.store(1, Ordering::SeqCst);
            n_branch.notified().await;
            s_branch.store(2, Ordering::SeqCst);
        } => {}
        _ = async {
            tokio::task::yield_now().await;
        } => {}
    }
}
