use std::sync::{Arc, Mutex};

#[tokio::main]
async fn main() {
    let m1 = Arc::new(Mutex::new(1i32));
    let m2 = Arc::new(Mutex::new(2i32));

    let m1_t = Arc::clone(&m1);
    let m2_t = Arc::clone(&m2);
    let th = std::thread::spawn(move || {
        let g1 = m1_t.lock().unwrap();
        let g2 = m2_t.lock().unwrap();
        drop(g2);
        drop(g1);
    });

    let m1_a = Arc::clone(&m1);
    let m2_a = Arc::clone(&m2);
    let tk = tokio::spawn(async move {
        let g2 = m2_a.lock().unwrap();
        let g1 = m1_a.lock().unwrap();
        drop(g1);
        drop(g2);
    });

    let _ = th.join();
    let _ = tk.await;
}
