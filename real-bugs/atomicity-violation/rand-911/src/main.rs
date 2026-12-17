use rand::rngs::adapter::ReseedingRng;
use rand::rngs::OsRng;
use rand::{RngCore, SeedableRng};
use rand_chacha::ChaCha20Core;
use std::thread;

// Exercises rand =0.7.2 (`ReseedingRng::reseed_and_generate` / `register_fork_handler` check-then-set, issue #911).
fn spawn_reseed() -> u64 {
    let core = ChaCha20Core::from_rng(OsRng).expect("os rng");
    let mut rng = ReseedingRng::new(core, 0, OsRng);
    rng.next_u64()
}

fn main() {
    let t1 = thread::spawn(spawn_reseed);
    let t2 = thread::spawn(spawn_reseed);
    let _ = t1.join();
    let _ = t2.join();
}
