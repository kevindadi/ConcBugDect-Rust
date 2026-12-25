//! PTA Benchmark (Scalability): Dense cyclic bipartite pointer-flow solver stress.
//!
//! Creates a 16-object pool routed through a dense multi-stage butterfly mesh
//! with cyclic `&mut` swaps, indirect field loads/stores, and 32 lock probes
//! to measure pure PTA `build_us`, `solve_us`, and `export_us` overhead
//! (worklist re-propagation, bitset/delta-prop, SCC cycle elimination, and
//! `LocArena` lookup indexing) while keeping two disjoint pools (`pool_a` vs
//! `pool_b`) completely separated.

use std::hint::black_box;
use std::sync::{Arc, Mutex};

struct Mesh8 {
    s0: Arc<Mutex<i32>>,
    s1: Arc<Mutex<i32>>,
    s2: Arc<Mutex<i32>>,
    s3: Arc<Mutex<i32>>,
    s4: Arc<Mutex<i32>>,
    s5: Arc<Mutex<i32>>,
    s6: Arc<Mutex<i32>>,
    s7: Arc<Mutex<i32>>,
}

impl Mesh8 {
    #[inline(never)]
    fn new_pool(base: i32) -> Self {
        Self {
            s0: Arc::new(Mutex::new(base)),
            s1: Arc::new(Mutex::new(base + 1)),
            s2: Arc::new(Mutex::new(base + 2)),
            s3: Arc::new(Mutex::new(base + 3)),
            s4: Arc::new(Mutex::new(base + 4)),
            s5: Arc::new(Mutex::new(base + 5)),
            s6: Arc::new(Mutex::new(base + 6)),
            s7: Arc::new(Mutex::new(base + 7)),
        }
    }
}

#[inline(never)]
fn mix_stage_1(m: &mut Mesh8) {
    if black_box(true) {
        std::mem::swap(&mut m.s0, &mut m.s1);
        std::mem::swap(&mut m.s2, &mut m.s3);
        std::mem::swap(&mut m.s4, &mut m.s5);
        std::mem::swap(&mut m.s6, &mut m.s7);
    }
}

#[inline(never)]
fn mix_stage_2(m: &mut Mesh8) {
    if black_box(true) {
        std::mem::swap(&mut m.s0, &mut m.s2);
        std::mem::swap(&mut m.s1, &mut m.s3);
        std::mem::swap(&mut m.s4, &mut m.s6);
        std::mem::swap(&mut m.s5, &mut m.s7);
    }
}

#[inline(never)]
fn mix_stage_3(m: &mut Mesh8) {
    if black_box(true) {
        std::mem::swap(&mut m.s0, &mut m.s4);
        std::mem::swap(&mut m.s1, &mut m.s5);
        std::mem::swap(&mut m.s2, &mut m.s6);
        std::mem::swap(&mut m.s3, &mut m.s7);
    }
}

#[inline(never)]
fn butterfly_round(m: &mut Mesh8, rounds: u32) {
    if rounds == 0 {
        return;
    }
    mix_stage_1(m);
    mix_stage_2(m);
    mix_stage_3(m);
    // Explicit field-copy cycle inside the same pool (creates a true 8-node SCC).
    let t = Arc::clone(&m.s0);
    m.s0 = Arc::clone(&m.s1);
    m.s1 = Arc::clone(&m.s2);
    m.s2 = Arc::clone(&m.s3);
    m.s3 = Arc::clone(&m.s4);
    m.s4 = Arc::clone(&m.s5);
    m.s5 = Arc::clone(&m.s6);
    m.s6 = Arc::clone(&m.s7);
    m.s7 = t;
    butterfly_round(m, rounds - 1);
}

macro_rules! def_probes {
    ($($name:ident),* $(,)?) => {
        $(
            #[inline(never)]
            fn $name(m: &Mutex<i32>) {
                let mut g = m.lock().unwrap();
                *g += 1;
            }
        )*
    };
}

def_probes!(
    probe_a0, probe_a1, probe_a2, probe_a3, probe_a4, probe_a5, probe_a6, probe_a7,
    probe_b0, probe_b1, probe_b2, probe_b3, probe_b4, probe_b5, probe_b6, probe_b7,
);

fn main() {
    let mut pool_a = Mesh8::new_pool(0);
    let mut pool_b = Mesh8::new_pool(100);

    butterfly_round(&mut pool_a, black_box(2));
    butterfly_round(&mut pool_b, black_box(2));

    probe_a0(&pool_a.s0);
    probe_a1(&pool_a.s1);
    probe_a2(&pool_a.s2);
    probe_a3(&pool_a.s3);
    probe_a4(&pool_a.s4);
    probe_a5(&pool_a.s5);
    probe_a6(&pool_a.s6);
    probe_a7(&pool_a.s7);

    probe_b0(&pool_b.s0);
    probe_b1(&pool_b.s1);
    probe_b2(&pool_b.s2);
    probe_b3(&pool_b.s3);
    probe_b4(&pool_b.s4);
    probe_b5(&pool_b.s5);
    probe_b6(&pool_b.s6);
    probe_b7(&pool_b.s7);
}
