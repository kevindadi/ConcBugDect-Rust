use std::sync::atomic::{AtomicUsize, Ordering};

pub struct AtomicCounter {
    val: AtomicUsize,
}

impl AtomicCounter {
    pub fn new(init: usize) -> Self {
        Self {
            val: AtomicUsize::new(init),
        }
    }

    pub fn non_atomic_inc(&self) -> usize {
        let cur = self.val.load(Ordering::Relaxed);
        let next = cur.wrapping_add(1);
        self.val.store(next, Ordering::Relaxed);
        next
    }
}
