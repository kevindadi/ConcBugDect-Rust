use std::sync::Arc;
use tokio::sync::Notify;

#[tokio::main]
async fn main() {
    let notify = Arc::new(Notify::new());

    let n1 = Arc::clone(&notify);
    let waiter = tokio::spawn(async move {
        n1.notified().await;
    });

    let n2 = Arc::clone(&notify);
    let notifier = tokio::spawn(async move {
        n2.notify_waiters();
    });

    let _ = tokio::join!(waiter, notifier);
}
