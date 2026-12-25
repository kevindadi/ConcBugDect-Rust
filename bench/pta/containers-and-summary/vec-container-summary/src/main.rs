//! PTA Benchmark: `Vec<Arc<Mutex<i32>>>` push/index flow and summary tagging.
//!
//! Verifies that elements pushed into a `Vec` alias elements indexed out of
//! that `Vec`, are tagged as summary allocations (`summary_allocs`), and do
//! not alias an independent singleton mutex allocated outside the `Vec`.

use std::hint::black_box;
use std::sync::{Arc, Mutex};

#[inline(never)]
fn probe_pushed(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_indexed(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_outside(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

fn main() {
    let m_in = Arc::new(Mutex::new(1));
    let m_other = Arc::new(Mutex::new(2));
    let m_outside = Arc::new(Mutex::new(3));

    probe_pushed(&m_in);

    let mut v: Vec<Arc<Mutex<i32>>> = Vec::new();
    v.push(Arc::clone(&m_in));
    v.push(m_other);

    let idx = black_box(0usize);
    probe_indexed(&v[idx]);
    probe_outside(&m_outside);
}
