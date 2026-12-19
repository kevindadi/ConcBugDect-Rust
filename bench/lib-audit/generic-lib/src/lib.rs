use std::marker::PhantomData;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

pub struct GenericBank<T> {
    a: Mutex<T>,
    b: Mutex<T>,
}

impl<T> GenericBank<T> {
    pub fn new(a: T, b: T) -> Self {
        Self {
            a: Mutex::new(a),
            b: Mutex::new(b),
        }
    }

    pub fn transfer_ab(&self) {
        let _ga = self.a.lock().unwrap();
        let _gb = self.b.lock().unwrap();
    }

    pub fn with_a_locked<F: FnOnce()>(&self, f: F) {
        let _ga = self.a.lock().unwrap();
        f();
    }
}

impl<U> GenericBank<U> {
    pub fn transfer_ba(&self) {
        let _gb = self.b.lock().unwrap();
        let _ga = self.a.lock().unwrap();
    }
}

pub struct GenericCounter<T> {
    val: AtomicUsize,
    _marker: PhantomData<T>,
}

impl<T> GenericCounter<T> {
    pub fn new(v: usize) -> Self {
        Self {
            val: AtomicUsize::new(v),
            _marker: PhantomData,
        }
    }

    pub fn non_atomic_inc(&self) -> usize {
        let cur = self.val.load(Ordering::Relaxed);
        let next = cur.wrapping_add(1);
        self.val.store(next, Ordering::Relaxed);
        next
    }
}

#[cfg(test)]
mod tests {
    use super::GenericBank;

    #[test]
    fn test_pure_arithmetic() {
        assert_eq!(2 + 2, 4);
    }

    #[test]
    fn test_closure_reentrant_deadlock() {
        let bank = GenericBank::new(1u32, 2u32);
        bank.with_a_locked(|| {
            bank.transfer_ab();
        });
    }
}
