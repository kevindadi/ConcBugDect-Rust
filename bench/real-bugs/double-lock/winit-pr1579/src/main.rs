use parking_lot::Mutex;
use std::sync::Arc;
use std::thread;

struct SharedState {
    restore_position: Option<(i32, i32)>,
    last_position: (i32, i32),
}

struct UnownedWindow {
    shared_state: Mutex<SharedState>,
}

impl UnownedWindow {
    fn new() -> Self {
        Self {
            shared_state: Mutex::new(SharedState {
                restore_position: Some((100, 200)),
                last_position: (0, 0),
            }),
        }
    }

    #[inline(never)]
    fn set_position_inner(&self, x: i32, y: i32) {
        let mut shared_state = self.shared_state.lock();
        shared_state.last_position = (x, y);
    }

    // Reproduces rust-windowing/winit#1579 (src/platform_impl/linux/x11/window.rs):
    // `shared_state_lock` is held while calling `self.set_position_inner()`, which locks `self.shared_state` again.
    #[inline(never)]
    fn set_fullscreen_inner(&self) {
        let mut shared_state_lock = self.shared_state.lock();
        if let Some(position) = shared_state_lock.restore_position.take() {
            self.set_position_inner(position.0, position.1);
        }
    }
}

fn main() {
    let win = Arc::new(UnownedWindow::new());
    let w1 = Arc::clone(&win);
    let t = thread::spawn(move || {
        w1.set_fullscreen_inner();
    });
    let _ = t.join();
}
