//! Async PTA Benchmark (Tokio):
//! `tokio::spawn(async move { Arc::clone(&m1) }).await.unwrap()` return-value
//! alias propagation through `tokio::task::JoinHandle`, plus async `tokio::sync::Mutex`
//! capture isolation across two distinct spawned tasks.

use std::sync::Arc;
use tokio::sync::Mutex;

#[inline(never)]
fn probe_std_m1_orig(m: &std::sync::Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_std_m1_joined(m: &std::sync::Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_std_m2_isolated(m: &std::sync::Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

#[inline(never)]
async fn probe_tokio_m1_task(m: &Mutex<i32>) {
    let mut g = m.lock().await;
    *g += 1;
}

#[inline(never)]
async fn probe_tokio_m1_joined(m: &Mutex<i32>) {
    let mut g = m.lock().await;
    *g += 2;
}

#[inline(never)]
async fn probe_tokio_m2_isolated(m: &Mutex<i32>) {
    let mut g = m.lock().await;
    *g += 3;
}

#[tokio::main]
async fn main() {
    let sm1 = Arc::new(std::sync::Mutex::new(1));
    let sm2 = Arc::new(std::sync::Mutex::new(2));
    probe_std_m1_orig(&sm1);
    probe_std_m2_isolated(&sm2);

    let sm1_cap = Arc::clone(&sm1);
    let h_std = tokio::spawn(async move {
        tokio::task::yield_now().await;
        sm1_cap
    });
    let sm1_ret = h_std.await.unwrap();
    probe_std_m1_joined(&sm1_ret);

    let tm1 = Arc::new(Mutex::new(10));
    let tm2 = Arc::new(Mutex::new(20));
    probe_tokio_m2_isolated(&tm2).await;

    let tm1_cap = Arc::clone(&tm1);
    let h_tok = tokio::spawn(async move {
        probe_tokio_m1_task(&tm1_cap).await;
        tm1_cap
    });
    let tm1_ret = h_tok.await.unwrap();
    probe_tokio_m1_joined(&tm1_ret).await;
}
