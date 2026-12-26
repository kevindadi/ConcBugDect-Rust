//! Async PTA Benchmark: Context-sensitive `async fn` called at two distinct `.await` sites.
//!
//! Passes two distinct `Arc<Mutex<i32>>` allocations through the same `async fn`
//! across an `.await` yield point. Under `k = 0` both merge; under `k >= 1`,
//! coroutine environment binding must preserve call-site isolation so `r1` and `r2`
//! stay strictly disjoint.

use std::future::Future;
use std::pin::Pin;
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Waker};

struct YieldOnce(bool);

impl Future for YieldOnce {
    type Output = ();
    fn poll(mut self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<()> {
        if self.0 {
            Poll::Ready(())
        } else {
            self.0 = true;
            Poll::Pending
        }
    }
}

fn block_on<F: Future>(fut: F) -> F::Output {
    let mut fut = std::pin::pin!(fut);
    let waker = Waker::noop();
    let mut cx = Context::from_waker(waker);
    loop {
        if let Poll::Ready(v) = fut.as_mut().poll(&mut cx) {
            return v;
        }
    }
}

#[inline(never)]
async fn passthrough_async(m: Arc<Mutex<i32>>) -> Arc<Mutex<i32>> {
    YieldOnce(false).await;
    m
}

#[inline(never)]
fn probe_m1_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_m1_ret(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_m2_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

#[inline(never)]
fn probe_m2_ret(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 4;
}

async fn driver() {
    let m1 = Arc::new(Mutex::new(1));
    let m2 = Arc::new(Mutex::new(2));

    probe_m1_orig(&m1);
    probe_m2_orig(&m2);

    let r1 = passthrough_async(Arc::clone(&m1)).await;
    let r2 = passthrough_async(Arc::clone(&m2)).await;

    probe_m1_ret(&r1);
    probe_m2_ret(&r2);
}

fn main() {
    block_on(driver());
}
