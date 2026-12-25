//! PTA Benchmark: Capturing closures stored inside structs and invoked generically.
//!
//! Two distinct structs hold closures capturing two independent `Arc<Mutex<i32>>`
//! allocations. Verifies both closure callee resolution and captured-upvar
//! alias separation.

use std::sync::{Arc, Mutex};

struct Runner<F: Fn()> {
    cb: F,
}

impl<F: Fn()> Runner<F> {
    #[inline(never)]
    fn run(&self) {
        (self.cb)();
    }
}

#[inline(never)]
fn probe_a_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 1;
}

#[inline(never)]
fn probe_a_cb(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 2;
}

#[inline(never)]
fn probe_b_orig(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 3;
}

#[inline(never)]
fn probe_b_cb(m: &Mutex<i32>) {
    let mut g = m.lock().unwrap();
    *g += 4;
}

fn main() {
    let ma = Arc::new(Mutex::new(1));
    let mb = Arc::new(Mutex::new(2));

    let ma_cap = Arc::clone(&ma);
    let mb_cap = Arc::clone(&mb);

    let ra = Runner {
        cb: move || {
            probe_a_cb(&ma_cap);
        },
    };
    let rb = Runner {
        cb: move || {
            probe_b_cb(&mb_cap);
        },
    };

    probe_a_orig(&ma);
    probe_b_orig(&mb);

    ra.run();
    rb.run();
}
