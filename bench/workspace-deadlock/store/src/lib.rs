use std::sync::Mutex;

pub struct DualStore {
    a: Mutex<i32>,
    b: Mutex<i32>,
}

impl DualStore {
    pub fn new() -> Self {
        Self {
            a: Mutex::new(1),
            b: Mutex::new(2),
        }
    }

    pub fn lock_ab(&self) -> i32 {
        let ga = self.a.lock().unwrap();
        let gb = self.b.lock().unwrap();
        *ga + *gb
    }

    pub fn lock_ba(&self) -> i32 {
        let gb = self.b.lock().unwrap();
        let ga = self.a.lock().unwrap();
        *ga + *gb
    }
}
