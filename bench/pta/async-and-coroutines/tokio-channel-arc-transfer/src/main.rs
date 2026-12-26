//! Async PTA Benchmark (Tokio):
//! Pointer/lock transfer across `tokio::sync::mpsc` and `tokio::sync::oneshot`
//! channels between spawned async tasks, keeping an unrelated mutex disjoint.

use std::sync::{Arc, Mutex};
use tokio::sync::{mpsc, oneshot};

#[inline(never)]
fn probe_mpsc_sent(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_mpsc_received(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_oneshot_sent(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

#[inline(never)]
fn probe_oneshot_received(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 4;
}

#[inline(never)]
fn probe_unrelated(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 5;
}

#[tokio::main]
async fn main() {
    let m_mpsc = Arc::new(Mutex::new(1));
    let m_oneshot = Arc::new(Mutex::new(2));
    let m_other = Arc::new(Mutex::new(3));

    probe_mpsc_sent(&m_mpsc);
    probe_oneshot_sent(&m_oneshot);
    probe_unrelated(&m_other);

    let (tx, mut rx) = mpsc::channel::<Arc<Mutex<i32>>>(4);
    let m_send = Arc::clone(&m_mpsc);
    let producer = tokio::spawn(async move {
        let _ = tx.send(m_send).await;
    });
    let consumer = tokio::spawn(async move {
        if let Some(received) = rx.recv().await {
            probe_mpsc_received(&received);
        }
    });

    let (otx, orx) = oneshot::channel::<Arc<Mutex<i32>>>();
    let m_osend = Arc::clone(&m_oneshot);
    let o_prod = tokio::spawn(async move {
        let _ = otx.send(m_osend);
    });
    let o_cons = tokio::spawn(async move {
        if let Ok(received) = orx.await {
            probe_oneshot_received(&received);
        }
    });

    let _ = tokio::join!(producer, consumer, o_prod, o_cons);
}
