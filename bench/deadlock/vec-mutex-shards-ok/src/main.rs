use std::sync::Mutex;

fn main() {
    let shards = vec![Mutex::new(0_i32), Mutex::new(1_i32)];
    let _g0 = shards[0].lock().unwrap();
    let _g1 = shards[1].lock().unwrap();
}
