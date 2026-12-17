use crossbeam_channel::{bounded, select};
use std::thread;

// Exercises crossbeam-channel =0.4.2 (`SyncWaker::notify` AtomicBool load/store atomicity violation, issue #451).
fn main() {
    let (s1, r1) = bounded::<u64>(1);
    let (s2, r2) = bounded::<u64>(1);

    let t_send = thread::spawn(move || {
        let _ = s1.send(1);
        let _ = s2.send(2);
    });

    let t_recv = thread::spawn(move || {
        select! {
            recv(r1) -> msg => { let _ = msg; }
            recv(r2) -> msg => { let _ = msg; }
        }
        let _ = r1.try_recv();
        let _ = r2.try_recv();
    });

    let _ = t_send.join();
    let _ = t_recv.join();
}
