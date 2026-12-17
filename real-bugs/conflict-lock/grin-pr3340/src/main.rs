use parking_lot::RwLock;
use std::collections::HashMap;
use std::sync::Arc;
use std::thread;

struct WorkerStats {
    is_connected: bool,
}

struct StratumStats {
    num_workers: usize,
}

struct WorkersList {
    workers_list: Arc<RwLock<HashMap<usize, WorkerStats>>>,
    stratum_stats: Arc<RwLock<StratumStats>>,
}

impl WorkersList {
    fn new() -> Self {
        let mut wl = HashMap::new();
        wl.insert(1, WorkerStats { is_connected: true });
        Self {
            workers_list: Arc::new(RwLock::new(wl)),
            stratum_stats: Arc::new(RwLock::new(StratumStats { num_workers: 1 })),
        }
    }

    // Thread 1: acquires `workers_list.write()` -> `stratum_stats.write()` (mirrored in login/remove_worker)
    #[inline(never)]
    fn remove_worker(&self, worker_id: usize) {
        let mut wl = self.workers_list.write();
        wl.remove(&worker_id);
        self.stratum_stats.write().num_workers = wl.len();
    }

    // Thread 2: acquires `stratum_stats.write()` -> `workers_list.read()`
    #[inline(never)]
    fn update_stats(&self, worker_id: usize) {
        let mut ss = self.stratum_stats.write();
        if let Some(wl) = self.workers_list.read().get(&worker_id) {
            if wl.is_connected {
                ss.num_workers += 0;
            }
        }
    }
}

fn main() {
    let w = Arc::new(WorkersList::new());
    let w1 = Arc::clone(&w);
    let w2 = Arc::clone(&w);
    let t1 = thread::spawn(move || {
        w1.remove_worker(1);
    });
    let t2 = thread::spawn(move || {
        w2.update_stats(1);
    });
    let _ = t1.join();
    let _ = t2.join();
}
