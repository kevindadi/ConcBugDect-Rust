//! Async PTA Benchmark: `async fn` returning `Result<Arc<Mutex<i32>>, ()>`
//! unwrapped via the `?` (`Try::branch`) operator across `.await`.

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
async fn fetch_lock(m: Arc<Mutex<i32>>) -> Result<Arc<Mutex<i32>>, ()> {
    YieldOnce(false).await;
    Ok(m)
}

#[inline(never)]
fn probe_m1_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_m1_awaited(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_m2_isolated(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

async fn workflow(m1: Arc<Mutex<i32>>) -> Result<(), ()> {
    let lock = fetch_lock(m1).await?;
    probe_m1_awaited(&lock);
    Ok(())
}

fn main() {
    let m1 = Arc::new(Mutex::new(1));
    let m2 = Arc::new(Mutex::new(2));
    probe_m1_orig(&m1);
    probe_m2_isolated(&m2);
    let _ = block_on(workflow(Arc::clone(&m1)));
}
