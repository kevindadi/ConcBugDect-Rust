use std::sync::Once;
use std::thread;

// Extracted repro for rust-lang-nursery/lazy-static.rs#95:
// Calling Once::call_once recursively from inside its own initialization closure deadlocks.

static CONFIG_ONCE: Once = Once::new();
static mut CONFIG_VALUE: usize = 0;

fn init_config() {
    let nested = get_config();
    unsafe {
        CONFIG_VALUE = nested + 1;
    }
}

fn get_config() -> usize {
    CONFIG_ONCE.call_once(|| {
        init_config();
    });
    unsafe { CONFIG_VALUE }
}

fn main() {
    let t = thread::spawn(|| {
        let v = get_config();
        std::hint::black_box(v);
    });
    let _ = t.join();
}
