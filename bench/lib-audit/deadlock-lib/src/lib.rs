use std::sync::Mutex;

pub struct Bank {
    a: Mutex<u32>,
    b: Mutex<u32>,
}

impl Bank {
    pub fn new(a: u32, b: u32) -> Self {
        Self {
            a: Mutex::new(a),
            b: Mutex::new(b),
        }
    }

    pub fn transfer_ab(&self, amount: u32) -> u32 {
        let mut ga = self.a.lock().unwrap();
        let mut gb = self.b.lock().unwrap();
        *ga = ga.saturating_sub(amount);
        *gb += amount;
        *gb
    }

    pub fn transfer_ba(&self, amount: u32) -> u32 {
        let mut gb = self.b.lock().unwrap();
        let mut ga = self.a.lock().unwrap();
        *gb = gb.saturating_sub(amount);
        *ga += amount;
        *ga
    }
}

fn internal_reentrant(m: &Mutex<u32>) -> u32 {
    let g1 = m.lock().unwrap();
    let g2 = m.lock().unwrap();
    *g1 + *g2
}

pub fn trigger_helper(m: &Mutex<u32>) -> u32 {
    internal_reentrant(m)
}

pub struct ExclusivePair {
    x: Mutex<u32>,
    y: Mutex<u32>,
}

impl ExclusivePair {
    pub fn new() -> Self {
        Self {
            x: Mutex::new(0),
            y: Mutex::new(0),
        }
    }

    pub fn mut_xy(&mut self) -> u32 {
        let gx = self.x.lock().unwrap();
        let gy = self.y.lock().unwrap();
        *gx + *gy
    }

    pub fn mut_yx(&mut self) -> u32 {
        let gy = self.y.lock().unwrap();
        let gx = self.x.lock().unwrap();
        *gx + *gy
    }
}
