//! PTA Soundness Benchmark:
//! Fixed-size stack array of structs `[Holder; 2]` mixing constant and dynamic
//! by-value element reads/writes (`expand_aggregate_copy_ty` soundness with
//! `ConstIndex` vs wildcard `Index`).

use std::hint::black_box;
use std::sync::{Arc, Mutex};

#[derive(Clone)]
struct Holder {
    lock: Arc<Mutex<i32>>,
}

#[derive(Clone, Copy)]
struct RawHolder {
    ptr: *mut i32,
}

#[inline(never)]
fn probe_raw_orig(p: *mut i32) {
    unsafe {
        *p = 1;
    }
}

#[inline(never)]
fn probe_raw_dyn_read(p: *mut i32) {
    unsafe {
        *p = 2;
    }
}

#[inline(never)]
fn probe_raw_other(p: *mut i32) {
    unsafe {
        *p = 3;
    }
}

#[inline(never)]
fn probe_m1_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_m2_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_dyn_read(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

#[inline(never)]
fn probe_const_read_after_dyn_write(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 4;
}

#[inline(never)]
fn probe_isolated(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 5;
}

fn main() {
    let m1 = Arc::new(Mutex::new(1));
    let m2 = Arc::new(Mutex::new(2));
    let m3 = Arc::new(Mutex::new(3));
    let m_iso = Arc::new(Mutex::new(4));

    probe_m1_orig(&m1);
    probe_m2_orig(&m2);
    probe_isolated(&m_iso);

    // 1. Constant-initialized array of Copy structs, read by value via dynamic index `arr[i]`
    //    (directly exercises `expand_aggregate_copy_ty` with `src_prefix = [Index]`).
    let p1 = Box::into_raw(Box::new(10i32));
    let p2 = Box::into_raw(Box::new(20i32));
    let p3 = Box::into_raw(Box::new(30i32));
    probe_raw_orig(p1);
    probe_raw_other(p2);
    let raw_arr = [RawHolder { ptr: p1 }, RawHolder { ptr: p3 }];
    let i_raw = black_box(0usize);
    let copied_dyn: RawHolder = raw_arr[i_raw];
    probe_raw_dyn_read(copied_dyn.ptr);

    // 2. Constant-initialized array of structs, cloned via dynamic index `arr[i]`.
    let arr1 = [
        Holder { lock: Arc::clone(&m1) },
        Holder { lock: Arc::clone(&m3) },
    ];
    let i = black_box(0usize);
    let h_dyn = arr1[i].clone();
    probe_dyn_read(&h_dyn.lock);

    // 3. Dynamically written element `arr2[j] = Holder { m2 }`, read by value at constant `arr2[0]`.
    let mut arr2 = [
        Holder { lock: Arc::clone(&m3) },
        Holder { lock: Arc::clone(&m3) },
    ];
    let j = black_box(0usize);
    arr2[j] = Holder { lock: Arc::clone(&m2) };
    let [first, _second] = arr2;
    probe_const_read_after_dyn_write(&first.lock);

    unsafe {
        drop(Box::from_raw(p1));
        drop(Box::from_raw(p2));
        drop(Box::from_raw(p3));
    }
}
