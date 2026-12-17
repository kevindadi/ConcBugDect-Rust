use std::thread;

#[derive(Clone, Copy)]
struct SharedPtr(*mut i32);

unsafe impl Send for SharedPtr {}

impl SharedPtr {
    fn as_ptr(self) -> *mut i32 {
        self.0
    }
}

fn main() {
    let shared = Box::into_raw(Box::new(0_i32));
    let shared = SharedPtr(shared);

    let reader_a_shared = shared;
    let reader_a = thread::spawn(move || unsafe {
        let ptr = reader_a_shared.as_ptr();
        let _ = *ptr + 1;
    });

    let reader_b_shared = shared;
    let reader_b = thread::spawn(move || unsafe {
        let ptr = reader_b_shared.as_ptr();
        let _ = *ptr + 2;
    });

    reader_a.join().unwrap();
    reader_b.join().unwrap();

    unsafe {
        drop(Box::from_raw(shared.as_ptr()));
    }
}
