use std::sync::{Arc, Mutex};
use std::thread;

#[inline(never)]
fn pure_helper(x: i32) -> i32 {
    x.wrapping_mul(3).wrapping_add(1)
}

#[inline(never)]
fn balanced_increment(m: &Mutex<i32>, delta: i32) {
    let mut g = m.lock().unwrap();
    *g += pure_helper(delta);
}

fn main() {
    let m1 = Arc::new(Mutex::new(0_i32));
    let m2 = Arc::new(Mutex::new(0_i32));

    let m1_c = Arc::clone(&m1);
    let t1 = thread::spawn(move || {
        balanced_increment(&m1_c, 1);
    });

    let m2_c = Arc::clone(&m2);
    let t2 = thread::spawn(move || {
        balanced_increment(&m2_c, 2);
    });

    t1.join().unwrap();
    t2.join().unwrap();
}
