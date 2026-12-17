use core::ptr::addr_of_mut;
use heapless::pool::boxed::BoxBlock;
use std::thread;

heapless::box_pool!(MyPool: u64);

static mut BLOCK1: BoxBlock<u64> = BoxBlock::new();
static mut BLOCK2: BoxBlock<u64> = BoxBlock::new();

// Exercises heapless =0.9.3 RUSTSEC-2026-0580 (Treiber stack pool race).
fn main() {
    unsafe {
        MyPool.manage(addr_of_mut!(BLOCK1).as_mut().unwrap());
        MyPool.manage(addr_of_mut!(BLOCK2).as_mut().unwrap());
    }

    let t1 = thread::spawn(|| {
        if let Ok(b) = MyPool.alloc(1) {
            drop(b);
        }
    });
    let t2 = thread::spawn(|| {
        if let Ok(b) = MyPool.alloc(2) {
            drop(b);
        }
    });

    let _ = t1.join();
    let _ = t2.join();
}
