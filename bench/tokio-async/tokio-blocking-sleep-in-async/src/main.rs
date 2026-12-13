use std::time::Duration;

#[tokio::main]
async fn main() {
    std::thread::sleep(Duration::from_millis(10));
}
