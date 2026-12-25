//! PTA Benchmark: Tuple fields and enum variant payload projections.
//!
//! Verifies that tuple elements `(Arc<Mutex>, Arc<Mutex>)` stay distinct and
//! that distinct enum variants (`Holder::First` vs `Holder::Second`) preserve
//! alias precision when unwrapped via pattern matching.

use std::sync::{Arc, Mutex};

enum Holder {
    First(Arc<Mutex<i32>>),
    Second(Arc<Mutex<i32>>),
}

#[inline(never)]
fn probe_tuple0_a(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_tuple0_b(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_tuple1(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

#[inline(never)]
fn probe_enum_first(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 4;
}

#[inline(never)]
fn probe_enum_second(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 5;
}

#[inline(never)]
fn probe_enum_first_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 6;
}

fn main() {
    let tup = (Arc::new(Mutex::new(10)), Arc::new(Mutex::new(20)));
    let t0_alias = Arc::clone(&tup.0);
    probe_tuple0_a(&tup.0);
    probe_tuple0_b(&t0_alias);
    probe_tuple1(&tup.1);

    let m_first = Arc::new(Mutex::new(30));
    let m_second = Arc::new(Mutex::new(40));
    let h1 = Holder::First(Arc::clone(&m_first));
    let h2 = Holder::Second(Arc::clone(&m_second));

    probe_enum_first_orig(&m_first);
    if let Holder::First(inner) = &h1 {
        probe_enum_first(inner);
    }
    if let Holder::Second(inner) = &h2 {
        probe_enum_second(inner);
    }
}
