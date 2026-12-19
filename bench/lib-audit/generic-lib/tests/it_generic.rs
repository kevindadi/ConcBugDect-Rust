use std::sync::Arc;
use std::thread;

use generic_lib::GenericBank;

#[test]
fn it_threaded_abba() {
    let bank = Arc::new(GenericBank::new(1u32, 2u32));
    let bank_bg = Arc::clone(&bank);
    let handle = thread::spawn(move || {
        bank_bg.transfer_ba();
    });
    bank.transfer_ab();
    handle.join().unwrap();
}
