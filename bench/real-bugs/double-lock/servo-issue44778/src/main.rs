use parking_lot::Mutex;
use std::sync::Arc;
use std::thread;

// Extracted repro inspired by servo/servo#44778 (PR #44781):
// Holding a registry Mutex while overwriting an entry evicts and drops the
// previous StreamEntry whose 2nd field has a custom Drop that re-locks the registry.

struct StreamMeta {
    id: u64,
}

impl Drop for StreamMeta {
    fn drop(&mut self) {
        std::hint::black_box(self.id);
    }
}

struct StreamHandle {
    registry: Arc<Mutex<Option<StreamEntry>>>,
}

impl Drop for StreamHandle {
    fn drop(&mut self) {
        let mut reg = self.registry.lock();
        std::hint::black_box(reg.is_some());
        let _ = &mut *reg;
    }
}

struct StreamEntry {
    _meta: StreamMeta,
    _handle: StreamHandle,
}

fn register_stream(registry: &Arc<Mutex<Option<StreamEntry>>>, id: u64) {
    let entry = StreamEntry {
        _meta: StreamMeta { id },
        _handle: StreamHandle {
            registry: Arc::clone(registry),
        },
    };
    let mut guard = registry.lock();
    // Overwriting drops the previous StreamEntry (_meta then _handle) while holding `guard`.
    *guard = Some(entry);
}

fn main() {
    let registry: Arc<Mutex<Option<StreamEntry>>> = Arc::new(Mutex::new(None));
    let reg_worker = Arc::clone(&registry);
    let t = thread::spawn(move || {
        register_stream(&reg_worker, 1);
        register_stream(&reg_worker, 2);
    });
    let _ = t.join();
}
