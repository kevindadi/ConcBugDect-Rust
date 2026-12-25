use heapless::spsc::Queue;
use std::thread;

// Exercises heapless =0.9.3 RUSTSEC-2026-0575 (`Spsc::peek` Relaxed vs Acquire ordering).
fn main() {
    let q: &'static mut Queue<u64, 8> = Box::leak(Box::new(Queue::new()));
    let (mut prod, mut cons) = q.split();

    let t1 = thread::spawn(move || {
        let _ = prod.enqueue(42);
        let _ = prod.enqueue(99);
    });
    let t2 = thread::spawn(move || {
        let _ = cons.peek();
        let _ = cons.dequeue();
    });

    let _ = t1.join();
    let _ = t2.join();
}
