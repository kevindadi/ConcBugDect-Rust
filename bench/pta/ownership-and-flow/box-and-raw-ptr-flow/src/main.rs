//! PTA Benchmark: `Box::into_raw` and raw-pointer flow through aggregate wrappers.
//!
//! Tests raw-pointer alias preservation across `Box::into_raw`, struct field
//! storage, and `unsafe` dereferences (`SharedMemAccess`) while separating two
//! distinct `Box<i32>` heap allocations.

#[derive(Clone, Copy)]
struct RawHolder {
    ptr: *mut i32,
}

#[inline(never)]
fn probe_ptr_a1(p: *mut i32) {
    unsafe {
        *p = 1;
    }
}

#[inline(never)]
fn probe_ptr_a2(p: *mut i32) {
    unsafe {
        *p = 2;
    }
}

#[inline(never)]
fn probe_ptr_b(p: *mut i32) {
    unsafe {
        *p = 3;
    }
}

#[inline(never)]
fn extract_ptr(h: RawHolder) -> *mut i32 {
    h.ptr
}

fn main() {
    let pa = Box::into_raw(Box::new(10i32));
    let pb = Box::into_raw(Box::new(20i32));

    let ha = RawHolder { ptr: pa };
    let pa2 = extract_ptr(ha);

    probe_ptr_a1(pa);
    probe_ptr_a2(pa2);
    probe_ptr_b(pb);

    unsafe {
        drop(Box::from_raw(pa));
        drop(Box::from_raw(pb));
    }
}
