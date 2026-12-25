use std::time::Duration;
use tokio::io::{AsyncReadExt, AsyncWriteExt, DuplexStream};

// Extracted repro inspired by tokio-rs/tokio#5684:
// Wrapping a non-cancel-safe `AsyncReadExt::read_exact` call in
// `tokio::time::timeout` can cancel the future mid-frame after partially
// consuming bytes from the underlying stream (probes FN-M4 without fabricated
// atomic writes).

async fn read_framed_message(mut reader: DuplexStream) {
    let mut buf = [0u8; 16];
    let _ = reader.read_exact(&mut buf).await;
}

async fn handle_session(reader: DuplexStream) {
    let _ = tokio::time::timeout(
        Duration::from_millis(10),
        read_framed_message(reader),
    )
    .await;
}

async fn send_partial(mut writer: DuplexStream) {
    let _ = writer.write_all(&[1, 2, 3, 4]).await;
}

#[tokio::main]
async fn main() {
    let (writer, reader) = tokio::io::duplex(64);
    let h_tx = tokio::spawn(send_partial(writer));
    let h_sess = tokio::spawn(handle_session(reader));
    let _ = h_tx.await;
    let _ = h_sess.await;
}
