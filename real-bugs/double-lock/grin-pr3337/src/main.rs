use parking_lot::RwLock;
use std::sync::Arc;
use std::thread;

struct ChainState {
    block_versions: usize,
    minimum_share_difficulty: u64,
}

struct JobTemplate {
    _job_id: u64,
    _difficulty: u64,
}

struct Handler {
    current_state: Arc<RwLock<ChainState>>,
}

impl Handler {
    fn new() -> Self {
        Self {
            current_state: Arc::new(RwLock::new(ChainState {
                block_versions: 2,
                minimum_share_difficulty: 10,
            })),
        }
    }

    // Reproduces mimblewimble/grin#3337 (servers/src/mining/stratumserver.rs):
    // Both field expressions evaluate `self.current_state.read()` in a single struct literal,
    // keeping the first ReadGuard alive until the semicolon after JobTemplate construction.
    #[inline(never)]
    fn build_block_template(&self) -> JobTemplate {
        JobTemplate {
            _job_id: (self.current_state.read().block_versions - 1) as u64,
            _difficulty: self.current_state.read().minimum_share_difficulty,
        }
    }

    #[inline(never)]
    fn update_state(&self, diff: u64) {
        let mut st = self.current_state.write();
        st.block_versions += 1;
        st.minimum_share_difficulty = diff;
    }
}

fn main() {
    let h = Arc::new(Handler::new());
    let h1 = Arc::clone(&h);
    let h2 = Arc::clone(&h);
    let t1 = thread::spawn(move || {
        let _jt = h1.build_block_template();
    });
    let t2 = thread::spawn(move || {
        h2.update_state(20);
    });
    let _ = t1.join();
    let _ = t2.join();
}
