use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::thread;

fn main() {
    let data = Arc::new(AtomicUsize::new(0));
    let ready = Arc::new(AtomicBool::new(false));

    let p_data = Arc::clone(&data);
    let p_ready = Arc::clone(&ready);
    let producer = thread::spawn(move || {
        p_data.store(42, Ordering::Relaxed);
        p_ready.store(true, Ordering::Relaxed);
    });

    let c_data = Arc::clone(&data);
    let c_ready = Arc::clone(&ready);
    let consumer = thread::spawn(move || {
        if c_ready.load(Ordering::Relaxed) {
            let _ = c_data.load(Ordering::Relaxed);
        }
    });

    producer.join().unwrap();
    consumer.join().unwrap();
}
