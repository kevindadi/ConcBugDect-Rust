use std::sync::Arc;
use tokio::sync::Notify;

// Extracted repro inspired by tokio-rs/tokio#3757:
// notify_waiters() only wakes currently registered waiters and stores no permit,
// so if broadcast_change runs before wait_for_change calls notified().await, the wakeup is lost.

async fn wait_for_change(notify: Arc<Notify>) {
    notify.notified().await;
}

async fn broadcast_change(notify: Arc<Notify>) {
    notify.notify_waiters();
}

#[tokio::main]
async fn main() {
    let notify = Arc::new(Notify::new());
    let h1 = tokio::spawn(wait_for_change(Arc::clone(&notify)));
    let h2 = tokio::spawn(broadcast_change(notify));
    let _ = h1.await;
    let _ = h2.await;
}
