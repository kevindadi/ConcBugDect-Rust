use std::sync::{Arc, Mutex};

fn noop(_m: &Arc<Mutex<i32>>) {}

fn relock(m: &Arc<Mutex<i32>>) {
    let _g = m.lock().unwrap();
}

fn main() {
    let m = Arc::new(Mutex::new(0i32));
    let f: fn(&Arc<Mutex<i32>>) = if std::env::args().len() > 1 {
        noop
    } else {
        relock
    };
    let _outer = m.lock().unwrap();
    f(&m);
}
