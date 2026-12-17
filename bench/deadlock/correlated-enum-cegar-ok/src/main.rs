use std::sync::{Arc, Mutex};
use std::thread;

#[derive(Copy, Clone)]
#[allow(dead_code)]
enum Mode {
    ReleaseEarly,
    KeepHeld,
}

fn main() {
    let m1 = Arc::new(Mutex::new(0_i32));
    let m2 = Arc::new(Mutex::new(0_i32));

    let m1_a = Arc::clone(&m1);
    let m2_a = Arc::clone(&m2);
    let t1 = thread::spawn(move || {
        let mode = Mode::ReleaseEarly;
        let g1 = m1_a.lock().unwrap();
        if matches!(mode, Mode::ReleaseEarly) {
            drop(g1);
        }
        let _g2 = m2_a.lock().unwrap();
    });

    let m1_b = Arc::clone(&m1);
    let m2_b = Arc::clone(&m2);
    let t2 = thread::spawn(move || {
        let _g2 = m2_b.lock().unwrap();
        let _g1 = m1_b.lock().unwrap();
    });

    t1.join().unwrap();
    t2.join().unwrap();
}
