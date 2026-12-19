use std::sync::mpsc::{self, Receiver, SyncSender};
use std::thread;

// Extracted repro inspired by spacejam/sled#1152:
// Two zero-capacity rendezvous sync_channel(0) pipes deadlocked when both
// commit_tx and flush_worker block on send() before reaching recv().
// Probes FN-M3 (sync_channel(0) capacity clamped to 1).

fn commit_tx(tx_req: SyncSender<u32>, rx_ack: Receiver<u32>) {
    let _ = tx_req.send(1);
    let _ = rx_ack.recv();
}

fn flush_worker(tx_ack: SyncSender<u32>, rx_req: Receiver<u32>) {
    let _ = tx_ack.send(2);
    let _ = rx_req.recv();
}

fn main() {
    let (tx_req, rx_req) = mpsc::sync_channel::<u32>(0);
    let (tx_ack, rx_ack) = mpsc::sync_channel::<u32>(0);
    let t1 = thread::spawn(move || commit_tx(tx_req, rx_ack));
    let t2 = thread::spawn(move || flush_worker(tx_ack, rx_req));
    let _ = t1.join();
    let _ = t2.join();
}
