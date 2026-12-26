//! Async PTA Benchmark:
//! 1. Nested `async move` block stored inside a wrapper struct field (`lhs_proj`
//!    on `AggregateKind::Coroutine` + `TyKind::Coroutine` flattening).
//! 2. `std::thread::spawn` returning `Arc<Mutex<i32>>` via `JoinHandle::join`.
//! 3. `OnceLock::get_or_init` and `Arc::downgrade` / `Weak::upgrade`.

use std::future::Future;
use std::pin::Pin;
use std::sync::{Arc, Mutex, OnceLock};
use std::task::{Context, Poll, Waker};
use std::thread;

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

struct FutBox<F> {
    tag: u32,
    inner: F,
}

#[inline(never)]
fn probe_m1_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_m1_nested_async(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_m1_thread_join(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

#[inline(never)]
fn probe_m1_weak_upgrade(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 4;
}

#[inline(never)]
fn probe_m1_oncelock(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 5;
}

#[inline(never)]
fn probe_m2_isolated(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 6;
}

async fn run_nested(m1: Arc<Mutex<i32>>) {
    let m_cap = Arc::clone(&m1);
    let wrapped = FutBox {
        tag: 7,
        inner: async move { m_cap },
    };
    let moved = wrapped;
    let _ = moved.tag;
    let out = moved.inner.await;
    probe_m1_nested_async(&out);
}

fn main() {
    let m1 = Arc::new(Mutex::new(1));
    let m2 = Arc::new(Mutex::new(2));

    probe_m1_orig(&m1);
    probe_m2_isolated(&m2);

    // 1. Nested `async move` stored in struct field and moved.
    block_on(run_nested(Arc::clone(&m1)));

    // 2. `std::thread::spawn` returning an `Arc<Mutex<i32>>` via `join()`.
    let m_thr = Arc::clone(&m1);
    let handle = thread::spawn(move || m_thr);
    let joined = handle.join().unwrap();
    probe_m1_thread_join(&joined);

    // 3. `Arc::downgrade` -> `Weak::upgrade`.
    let weak = Arc::downgrade(&m1);
    if let Some(upgraded) = weak.upgrade() {
        probe_m1_weak_upgrade(&upgraded);
    }

    // 4. `OnceLock::get_or_init` initializing from a closure.
    let cell: OnceLock<Arc<Mutex<i32>>> = OnceLock::new();
    let m_init = Arc::clone(&m1);
    let got = cell.get_or_init(|| m_init);
    probe_m1_oncelock(got);
}
