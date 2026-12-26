//! PTA Soundness Benchmark:
//! 1. `?` operator (`Try::branch`) on `Option<&Arc<Mutex<i32>>>` from `HashMap::get`
//!    and `Result<Arc<Mutex<i32>>, ()>`.
//! 2. `vec![Arc::clone(&m1), ...]` macro (`Rvalue::ShallowInitBox` + `alloc::slice::into_vec`).

use std::collections::HashMap;
use std::hint::black_box;
use std::sync::{Arc, Mutex};

#[inline(never)]
fn probe_m1_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_m1_try_opt(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_m1_try_res(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

#[inline(never)]
fn probe_m1_vec_macro(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 4;
}

#[inline(never)]
fn probe_m2_isolated(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 5;
}

#[inline(never)]
fn lookup_with_try(map: &HashMap<u32, Arc<Mutex<i32>>>) -> Option<()> {
    let m = map.get(&1)?;
    probe_m1_try_opt(m);
    Some(())
}

#[inline(never)]
fn unwrap_result_with_try(res: Result<Arc<Mutex<i32>>, ()>) -> Result<(), ()> {
    let m = res?;
    probe_m1_try_res(&m);
    Ok(())
}

fn main() {
    let m1 = Arc::new(Mutex::new(1));
    let m2 = Arc::new(Mutex::new(2));

    probe_m1_orig(&m1);
    probe_m2_isolated(&m2);

    let mut map = HashMap::new();
    map.insert(1u32, Arc::clone(&m1));
    let _ = lookup_with_try(&map);

    let res: Result<Arc<Mutex<i32>>, ()> = Ok(Arc::clone(&m1));
    let _ = unwrap_result_with_try(res);

    let items = vec![Arc::clone(&m1)];
    let idx = black_box(0usize);
    probe_m1_vec_macro(&items[idx]);
}
