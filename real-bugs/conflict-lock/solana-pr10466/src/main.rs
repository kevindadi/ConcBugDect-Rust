use std::sync::{Arc, RwLock};
use std::thread;

struct Bank {
    stakes: RwLock<u64>,
    hash: RwLock<u64>,
}

impl Bank {
    fn new() -> Self {
        Self {
            stakes: RwLock::new(100),
            hash: RwLock::new(1),
        }
    }

    // Reproduces solana-labs/solana#10466 (runtime/src/bank.rs):
    // compare_bank holds `stakes.read()` across `hash.read()`.
    #[inline(never)]
    fn compare_bank(&self, other: &Self) -> bool {
        let st = self.stakes.read().unwrap();
        let bh = self.hash.read().unwrap();
        *st == *other.stakes.read().unwrap() && *bh == *other.hash.read().unwrap()
    }

    // freeze holds `hash.write()` and calls `collect_rewards()` which acquires `stakes.write()`.
    #[inline(never)]
    fn collect_rewards(&self) -> u64 {
        let mut st = self.stakes.write().unwrap();
        *st += 1;
        *st
    }

    #[inline(never)]
    fn freeze(&self) {
        let mut bh = self.hash.write().unwrap();
        *bh += self.collect_rewards();
    }
}

fn main() {
    let bank_a = Arc::new(Bank::new());
    let bank_b = Arc::new(Bank::new());
    let a1 = Arc::clone(&bank_a);
    let b1 = Arc::clone(&bank_b);
    let a2 = Arc::clone(&bank_a);

    let t1 = thread::spawn(move || {
        let _ = a1.compare_bank(&b1);
    });
    let t2 = thread::spawn(move || {
        a2.freeze();
    });
    let _ = t1.join();
    let _ = t2.join();
}
