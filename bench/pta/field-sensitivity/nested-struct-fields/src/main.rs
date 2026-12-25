//! PTA Benchmark: Multi-level nested struct field projections.
//!
//! Distinguishes `outer.left.m1`, `outer.left.m2`, and `outer.right.m1`
//! through method receivers (`&self`) while keeping two aliases to
//! `outer.left.m1` unified.

use std::sync::{Arc, Mutex};

struct Inner {
    m1: Mutex<i32>,
    m2: Mutex<i32>,
}

struct Outer {
    left: Inner,
    right: Inner,
}

impl Outer {
    #[inline(never)]
    fn left_m1(&self) -> &Mutex<i32> {
        &self.left.m1
    }

    #[inline(never)]
    fn left_m2(&self) -> &Mutex<i32> {
        &self.left.m2
    }

    #[inline(never)]
    fn right_m1(&self) -> &Mutex<i32> {
        &self.right.m1
    }
}

#[inline(never)]
fn probe_left_m1_a(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_left_m1_b(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_left_m2(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

#[inline(never)]
fn probe_right_m1(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 4;
}

fn main() {
    let outer = Arc::new(Outer {
        left: Inner {
            m1: Mutex::new(1),
            m2: Mutex::new(2),
        },
        right: Inner {
            m1: Mutex::new(3),
            m2: Mutex::new(4),
        },
    });
    let alias = Arc::clone(&outer);
    probe_left_m1_a(outer.left_m1());
    probe_left_m1_b(&alias.left.m1);
    probe_left_m2(outer.left_m2());
    probe_right_m1(alias.right_m1());
}
