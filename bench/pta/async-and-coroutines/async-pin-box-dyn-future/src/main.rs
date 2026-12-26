//! Async PTA Benchmark: Type-erased `Pin<Box<dyn Future<Output = Arc<Mutex<i32>>>>>`.
//!
//! Tests virtual dispatch through `<Pin<Box<dyn Future>> as Future>::poll` so
//! the concrete coroutine implementations `produce_a` and `produce_b` are
//! discovered and their `Poll::Ready` return values stay separated.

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
async fn produce_a(m: Arc<Mutex<i32>>) -> Arc<Mutex<i32>> {
    YieldOnce(false).await;
    m
}

#[inline(never)]
async fn produce_b(m: Arc<Mutex<i32>>) -> Arc<Mutex<i32>> {
    YieldOnce(false).await;
    m
}

#[inline(never)]
fn probe_a_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_a_dyn(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_b_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

#[inline(never)]
fn probe_b_dyn(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 4;
}

async fn poll_a(fut: Pin<Box<dyn Future<Output = Arc<Mutex<i32>>>>>) {
    let out = fut.await;
    probe_a_dyn(&out);
}

async fn poll_b(fut: Pin<Box<dyn Future<Output = Arc<Mutex<i32>>>>>) {
    let out = fut.await;
    probe_b_dyn(&out);
}

fn main() {
    let ma = Arc::new(Mutex::new(1));
    let mb = Arc::new(Mutex::new(2));

    probe_a_orig(&ma);
    probe_b_orig(&mb);

    let fa: Pin<Box<dyn Future<Output = Arc<Mutex<i32>>>>> = Box::pin(produce_a(Arc::clone(&ma)));
    let fb: Pin<Box<dyn Future<Output = Arc<Mutex<i32>>>>> = Box::pin(produce_b(Arc::clone(&mb)));

    block_on(poll_a(fa));
    block_on(poll_b(fb));
}
