//! PTA Benchmark: `HashMap<u32, Arc<Mutex<i32>>>` insert/get round-trip.
//!
//! Tests whether a mutex stored into a `HashMap` via `insert` flows back to
//! `get` (soundness) without polluting an unrelated mutex outside the map
//! (precision — exposes missing `HashMap` call models / `UnknownModel` fallback).

use std::collections::HashMap;
use std::sync::{Arc, Mutex};

#[inline(never)]
fn probe_inserted(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_fetched(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_unrelated(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

fn main() {
    let m_in = Arc::new(Mutex::new(10));
    let m_unrelated = Arc::new(Mutex::new(20));

    probe_inserted(&m_in);

    let mut map: HashMap<u32, Arc<Mutex<i32>>> = HashMap::new();
    map.insert(1, Arc::clone(&m_in));

    if let Some(fetched) = map.get(&1) {
        probe_fetched(fetched);
    }
    probe_unrelated(&m_unrelated);
}
