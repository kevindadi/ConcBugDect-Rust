//! PTA Benchmark (Scalability): Cyclic pointer graph and multi-hop alias chain.
//!
//! Stresses Andersen fixed-point propagation (worklist churn, SCC cycles,
//! field-projected copies, and `Arc` ref-counting chains) across a ring of
//! mutually recursive / cyclic helpers manipulating a 4-field struct while
//! keeping a disjoint sentinel mutex unpolluted.

use std::hint::black_box;
use std::sync::{Arc, Mutex};

struct RingState {
    f0: Arc<Mutex<i32>>,
    f1: Arc<Mutex<i32>>,
    f2: Arc<Mutex<i32>>,
    f3: Arc<Mutex<i32>>,
}

#[inline(never)]
fn rotate_a(s: &mut RingState, depth: u32) {
    if depth == 0 {
        return;
    }
    let tmp = Arc::clone(&s.f0);
    s.f0 = Arc::clone(&s.f1);
    s.f1 = Arc::clone(&s.f2);
    s.f2 = tmp;
    rotate_b(s, depth - 1);
}

#[inline(never)]
fn rotate_b(s: &mut RingState, depth: u32) {
    if depth == 0 {
        return;
    }
    let tmp = Arc::clone(&s.f1);
    s.f1 = Arc::clone(&s.f2);
    s.f2 = Arc::clone(&s.f0);
    s.f0 = tmp;
    rotate_c(s, depth - 1);
}

#[inline(never)]
fn rotate_c(s: &mut RingState, depth: u32) {
    if depth == 0 {
        return;
    }
    let tmp = Arc::clone(&s.f2);
    s.f2 = Arc::clone(&s.f0);
    s.f0 = Arc::clone(&s.f1);
    s.f1 = tmp;
    rotate_a(s, depth - 1);
}

macro_rules! hop_fn {
    ($name:ident, $next:ident) => {
        #[inline(never)]
        fn $name(m: Arc<Mutex<i32>>) -> Arc<Mutex<i32>> {
            $next(Arc::clone(&m))
        }
    };
}

#[inline(never)]
fn hop_end(m: Arc<Mutex<i32>>) -> Arc<Mutex<i32>> {
    m
}

hop_fn!(hop_12, hop_end);
hop_fn!(hop_11, hop_12);
hop_fn!(hop_10, hop_11);
hop_fn!(hop_09, hop_10);
hop_fn!(hop_08, hop_09);
hop_fn!(hop_07, hop_08);
hop_fn!(hop_06, hop_07);
hop_fn!(hop_05, hop_06);
hop_fn!(hop_04, hop_05);
hop_fn!(hop_03, hop_04);
hop_fn!(hop_02, hop_03);
hop_fn!(hop_01, hop_02);

#[inline(never)]
fn probe_ring_f0(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_ring_f2(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_sentinel_a(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

#[inline(never)]
fn probe_sentinel_b(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 4;
}

fn main() {
    let mut ring = RingState {
        f0: Arc::new(Mutex::new(0)),
        f1: Arc::new(Mutex::new(1)),
        f2: Arc::new(Mutex::new(2)),
        f3: Arc::new(Mutex::new(3)),
    };
    rotate_a(&mut ring, black_box(2));

    let sentinel_hop = hop_01(Arc::clone(&ring.f3));
    let ring_hop = hop_01(Arc::clone(&ring.f0));

    probe_ring_f0(&ring_hop);
    probe_ring_f2(&ring.f2);
    probe_sentinel_a(&ring.f3);
    probe_sentinel_b(&sentinel_hop);
}
