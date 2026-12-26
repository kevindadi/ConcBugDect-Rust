//! Async PTA Benchmark: Cross-`.await` coroutine saved locals & projected aggregate returns.
//!
//! Inside one `async fn`:
//! 1. Calls a helper returning a `Pair { first, second }` stored directly across
//!    `.await` (projected coroutine destination `((*_1.0) as variant#N).k = make_pair()`).
//! 2. Suspends at two distinct `.await` points holding distinct locks (`m1` in
//!    variant#3 vs `m2` in variant#4), verifying coroutine variant separation so
//!    `variant#3.0` and `variant#4.0` do not spuriously merge.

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

struct LockPair {
    first: Arc<Mutex<i32>>,
    second: Arc<Mutex<i32>>,
}

#[inline(never)]
fn make_pair(a: Arc<Mutex<i32>>, b: Arc<Mutex<i32>>) -> LockPair {
    LockPair {
        first: a,
        second: b,
    }
}

#[inline(never)]
fn probe_a_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_b_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_after_await1(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

#[inline(never)]
fn probe_after_await2(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 4;
}

async fn run_two_phases(ma: Arc<Mutex<i32>>, mb: Arc<Mutex<i32>>) {
    {
        let pair1 = make_pair(Arc::clone(&ma), Arc::clone(&mb));
        YieldOnce(false).await;
        probe_after_await1(&pair1.first);
    }
    {
        let saved_b = Arc::clone(&mb);
        YieldOnce(false).await;
        probe_after_await2(&saved_b);
    }
}

fn main() {
    let ma = Arc::new(Mutex::new(1));
    let mb = Arc::new(Mutex::new(2));
    probe_a_orig(&ma);
    probe_b_orig(&mb);
    block_on(run_two_phases(Arc::clone(&ma), Arc::clone(&mb)));
}
