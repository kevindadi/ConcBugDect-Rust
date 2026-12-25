use std::sync::Arc;
use tokio::sync::{Mutex, Notify};

// Faithful repro of oxidecomputer/omicron#9259 (RFD 609 Futurelock):
// `hold_fut` is pinned outside `tokio::select!`, acquires `state`, and awaits
// `ready.notified()`. When `trigger.notified()` wins the select arm, the arm
// awaits `state.lock().await` while `hold_fut` is still alive on the stack
// holding `state` and is never polled or dropped again — causing a permanent
// deadlock (Futurelock, probes FN-M5).

async fn hold_and_wait(state: Arc<Mutex<u32>>, ready: Arc<Notify>) {
    let mut g = state.lock().await;
    *g += 1;
    ready.notified().await;
}

async fn process_request(state: Arc<Mutex<u32>>, ready: Arc<Notify>, trigger: Arc<Notify>) {
    let hold_fut = hold_and_wait(Arc::clone(&state), ready);
    tokio::pin!(hold_fut);
    tokio::select! {
        _ = &mut hold_fut => {}
        _ = trigger.notified() => {
            let _g2 = state.lock().await;
        }
    }
}

async fn fire_trigger(trigger: Arc<Notify>) {
    trigger.notify_one();
}

#[tokio::main]
async fn main() {
    let state = Arc::new(Mutex::new(0u32));
    let ready = Arc::new(Notify::new());
    let trigger = Arc::new(Notify::new());
    let h_trig = tokio::spawn(fire_trigger(Arc::clone(&trigger)));
    let h_req = tokio::spawn(process_request(state, ready, trigger));
    let _ = h_trig.await;
    let _ = h_req.await;
}
