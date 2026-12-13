use std::sync::{Arc, Mutex};

struct DropLocker {
    m: Arc<Mutex<i32>>,
}

impl Drop for DropLocker {
    fn drop(&mut self) {
        let _inner = self.m.lock().unwrap();
    }
}

fn main() {
    let m = Arc::new(Mutex::new(0i32));
    let _outer = m.lock().unwrap();
    {
        let _locker = DropLocker { m: Arc::clone(&m) };
    }
}
