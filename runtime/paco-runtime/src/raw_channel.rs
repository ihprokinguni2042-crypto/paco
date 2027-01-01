//! A channel of raw, type-erased values, for the compiler's FFI boundary.
//!
//! The typed [`crate::channel`] moves Rust values through a `VecDeque`; the
//! compiler cannot use it, because a Paco value's bytes are owned by Paco
//! drop glue, not by a Rust `Vec`. This channel stores each value in a ring
//! buffer allocated with the element type's alignment, moves bytes in and
//! out, and calls the element's drop glue for every value still queued when
//! the channel ends.

use std::alloc::{Layout, alloc, dealloc, handle_alloc_error};
use std::ptr::NonNull;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use crate::scheduler::{Runtime, SchedulerShared};
use crate::scope::check_cancelled;
use crate::sync::{Notify, Waiters};

/// Drops one value in place. The compiler passes the type's generated drop
/// glue, or null for a type with nothing to drop.
pub type ValueDrop = unsafe extern "C" fn(*mut u8);

#[derive(Clone, Copy)]
struct Element {
    size: usize,
    align: usize,
    drop_fn: Option<ValueDrop>,
}

struct Queue {
    buffer: Option<NonNull<u8>>,
    layout: Layout,
    capacity: usize,
    head: usize,
    len: usize,
    element: Element,
}

impl Queue {
    fn new(capacity: usize, element: Element) -> Self {
        let size = element.size.max(1);
        let layout = Layout::from_size_align(
            size.checked_mul(capacity).expect("channel capacity overflows"),
            element.align.max(1),
        )
        .expect("a channel element's layout is valid");
        // SAFETY: the layout has a non-zero size and a power-of-two align.
        let buffer = NonNull::new(unsafe { alloc(layout) }).unwrap_or_else(|| handle_alloc_error(layout));
        Self { buffer: Some(buffer), layout, capacity, head: 0, len: 0, element }
    }

    fn slot(&self, index: usize) -> *mut u8 {
        let offset = index * self.element.size;
        // SAFETY: `index < capacity`, and the allocation is `capacity *
        // element.size` bytes.
        unsafe { self.buffer.expect("a live queue has storage").as_ptr().add(offset) }
    }

    /// Takes the values out with their storage. What stays has room for none.
    fn take(&mut self) -> Self {
        let empty = Self { buffer: None, layout: self.layout, capacity: 0, head: 0, len: 0, element: self.element };
        std::mem::replace(self, empty)
    }

    /// # Safety
    /// `value` must point to `element.size` readable, initialized bytes.
    unsafe fn push(&mut self, value: *const u8) {
        debug_assert!(self.len < self.capacity);
        let slot = self.slot((self.head + self.len) % self.capacity);
        // SAFETY: the slot is inside the allocation, and `value` is readable
        // for the element's size; the two cannot overlap because the ring's
        // buffer is private to this channel.
        unsafe { std::ptr::copy_nonoverlapping(value, slot, self.element.size) };
        self.len += 1;
    }

    /// # Safety
    /// `out` must point to `element.size` writable bytes.
    unsafe fn pop(&mut self, out: *mut u8) {
        debug_assert!(self.len > 0);
        let slot = self.slot(self.head);
        // SAFETY: the slot holds an initialized value, and `out` is writable
        // for the element's size; they cannot overlap.
        unsafe { std::ptr::copy_nonoverlapping(slot, out, self.element.size) };
        self.head = (self.head + 1) % self.capacity;
        self.len -= 1;
    }

    /// Calls the element's drop glue for every queued value, then frees the
    /// storage. The caller must not hold the channel's lock: drop glue is
    /// user code and may use this channel.
    fn drop_values(mut self) {
        if let Some(drop_fn) = self.element.drop_fn {
            for index in 0..self.len {
                let slot = self.slot((self.head + index) % self.capacity);
                // SAFETY: each queued slot holds one live value, and the drop
                // glue expects a pointer to it.
                unsafe { drop_fn(slot) };
            }
        }
        self.free();
    }

    fn free(&mut self) {
        if let Some(buffer) = self.buffer.take() {
            // SAFETY: the buffer was allocated with this exact layout, and no
            // value reads it after this point.
            unsafe { dealloc(buffer.as_ptr(), self.layout) };
        }
    }
}

impl Drop for Queue {
    fn drop(&mut self) {
        // Values still queued here would have to run user drop glue, which
        // this `Drop` cannot do without a `self` by value; every path that
        // ends a channel drains the queue first. Free the storage, and let a
        // panic path leak the values rather than free them twice.
        self.free();
    }
}

// SAFETY: the buffer is private to the queue, which only its owning `Mutex`
// hands out, and every copy into or out of it happens under that lock.
unsafe impl Send for Queue {}

struct Inner {
    queue: Mutex<Queue>,
    element: Element,
    send_waiters: Waiters,
    recv_waiters: Waiters,
    closed: AtomicBool,
    sender_count: AtomicUsize,
    scheduler: Arc<SchedulerShared>,
}

impl Inner {
    /// Waiters register while holding `queue`, so flipping `closed` under the
    /// same lock guarantees every registered waiter sees the wakeup.
    fn close(&self) {
        {
            let _queue = self.queue.lock().expect("channel queue lock is never held across a panic");
            self.closed.store(true, Ordering::Release);
        }
        self.send_waiters.wake_all();
        self.recv_waiters.wake_all();
    }

    /// The receiver is gone: close the channel, drop the values nobody can
    /// receive, and wake every sender with an error.
    fn receiver_gone(&self) {
        let queue = {
            let mut queue = self.queue.lock().expect("channel queue lock is never held across a panic");
            self.closed.store(true, Ordering::Release);
            queue.take()
        };
        self.send_waiters.wake_all();
        self.recv_waiters.wake_all();
        queue.drop_values();
    }
}

pub struct Sender {
    inner: Arc<Inner>,
}

pub struct Receiver {
    inner: Arc<Inner>,
}

impl Clone for Sender {
    fn clone(&self) -> Self {
        self.inner.sender_count.fetch_add(1, Ordering::AcqRel);
        Self { inner: self.inner.clone() }
    }
}

/// Creates a channel whose elements are `element_size` bytes, aligned for
/// `element_align`, and dropped by `drop_fn` when the channel ends with them
/// still queued. `capacity` is at least 1.
pub fn channel(
    runtime: &Runtime,
    capacity: usize,
    element_size: usize,
    element_align: usize,
    drop_fn: Option<ValueDrop>,
) -> (Sender, Receiver) {
    assert!(capacity > 0, "a channel holds at least one value");
    let element = Element { size: element_size, align: element_align, drop_fn };
    let inner = Arc::new(Inner {
        queue: Mutex::new(Queue::new(capacity, element)),
        element,
        send_waiters: Waiters::default(),
        recv_waiters: Waiters::default(),
        closed: AtomicBool::new(false),
        sender_count: AtomicUsize::new(1),
        scheduler: runtime.shared().clone(),
    });
    (Sender { inner: inner.clone() }, Receiver { inner })
}

impl Sender {
    /// Moves one value into the channel. The value is copied into the queue on
    /// success, and dropped here when the channel is closed or the task is
    /// cancelled, so the caller never drops it. A cancelled task is unwinding
    /// on return, here and in [`Receiver::recv`].
    ///
    /// # Safety
    /// `value` must point to `element_size` readable, initialized bytes.
    pub unsafe fn send(&self, value: *const u8) -> bool {
        if check_cancelled() {
            // SAFETY: the caller guarantees `value` is one live element.
            unsafe { drop_unwinding(self.inner.element, value) };
            return false;
        }
        // SAFETY: the caller's guarantee is `try_send`'s, and the value stays
        // the caller's while `try_send` returns `None`; so for the call below.
        if let Some(sent) = unsafe { self.try_send(value, None) } {
            return sent;
        }
        loop {
            let notify = Notify::current(&self.inner.scheduler);
            // SAFETY: as above.
            if let Some(sent) = unsafe { self.try_send(value, Some(&notify)) } {
                return sent;
            }
            if let Err(cancelled) = notify.park() {
                self.stop_waiting(&notify);
                self.pass_on();
                cancelled.unwind();
                // SAFETY: as above.
                unsafe { drop_unwinding(self.inner.element, value) };
                return false;
            }
        }
    }

    /// Sends if the channel has room or is closed, as [`Sender::send`] does.
    /// Otherwise leaves the value with the caller, registers `waiter` to be
    /// notified of the next change, and returns `None`.
    ///
    /// # Safety
    /// As for [`Sender::send`].
    pub(crate) unsafe fn try_send(&self, value: *const u8, waiter: Option<&Notify>) -> Option<bool> {
        let inner = &self.inner;
        let mut queue = inner.queue.lock().expect("channel queue lock is never held across a panic");
        if inner.closed.load(Ordering::Acquire) {
            drop(queue);
            // SAFETY: the caller guarantees `value` is one initialized element.
            unsafe { drop_value(inner.element, value) };
            return Some(false);
        }
        if queue.len < queue.capacity {
            // SAFETY: the caller guarantees `value` is readable for the
            // element's size.
            unsafe { queue.push(value) };
            drop(queue);
            inner.recv_waiters.wake_one();
            return Some(true);
        }
        if let Some(waiter) = waiter {
            inner.send_waiters.add(waiter);
        }
        None
    }

    /// Takes back a waiter that `try_send` registered.
    pub(crate) fn stop_waiting(&self, waiter: &Notify) {
        self.inner.send_waiters.remove(waiter);
    }

    /// For a waiter that leaves without sending: it may have been woken for the
    /// room there is, which the next one can use.
    pub(crate) fn pass_on(&self) {
        let queue = self.inner.queue.lock().expect("channel queue lock is never held across a panic");
        if queue.len < queue.capacity {
            drop(queue);
            self.inner.send_waiters.wake_one();
        }
    }

    /// Closes the channel immediately, regardless of how many `Sender`
    /// clones remain. Queued values stay receivable.
    pub fn close(&self) {
        self.inner.close();
    }
}

impl Drop for Sender {
    fn drop(&mut self) {
        if self.inner.sender_count.fetch_sub(1, Ordering::AcqRel) == 1 {
            self.inner.close();
        }
    }
}

impl Receiver {
    /// Moves one value out of the channel into `out`.
    ///
    /// # Safety
    /// `out` must point to `element_size` writable bytes.
    pub unsafe fn recv(&self, out: *mut u8) -> bool {
        if check_cancelled() {
            return false;
        }
        // SAFETY: the caller's guarantee is `try_recv`'s; so for the call below.
        if let Some(received) = unsafe { self.try_recv(out, None) } {
            return received;
        }
        loop {
            let notify = Notify::current(&self.inner.scheduler);
            // SAFETY: as above.
            if let Some(received) = unsafe { self.try_recv(out, Some(&notify)) } {
                return received;
            }
            if let Err(cancelled) = notify.park() {
                self.stop_waiting(&notify);
                self.pass_on();
                cancelled.unwind();
                return false;
            }
        }
    }

    /// Receives if a value is queued, or fails if the channel is closed and
    /// empty, as [`Receiver::recv`] does. Otherwise registers `waiter` to be
    /// notified of the next change, and returns `None`.
    ///
    /// # Safety
    /// As for [`Receiver::recv`].
    pub(crate) unsafe fn try_recv(&self, out: *mut u8, waiter: Option<&Notify>) -> Option<bool> {
        let inner = &self.inner;
        let mut queue = inner.queue.lock().expect("channel queue lock is never held across a panic");
        if queue.len > 0 {
            // SAFETY: the caller guarantees `out` is writable for the
            // element's size.
            unsafe { queue.pop(out) };
            drop(queue);
            inner.send_waiters.wake_one();
            return Some(true);
        }
        if inner.closed.load(Ordering::Acquire) {
            return Some(false);
        }
        if let Some(waiter) = waiter {
            inner.recv_waiters.add(waiter);
        }
        None
    }

    /// Takes back a waiter that `try_recv` registered.
    pub(crate) fn stop_waiting(&self, waiter: &Notify) {
        self.inner.recv_waiters.remove(waiter);
    }

    /// For a waiter that leaves without receiving: it may have been woken for a
    /// value that is still there, which the next one can take.
    pub(crate) fn pass_on(&self) {
        let queue = self.inner.queue.lock().expect("channel queue lock is never held across a panic");
        if queue.len > 0 {
            drop(queue);
            self.inner.recv_waiters.wake_one();
        }
    }

    /// A consumer signalling it wants no more values; queued values stay
    /// receivable until the receiver is dropped.
    pub fn close(&self) {
        self.inner.close();
    }
}

impl Drop for Receiver {
    fn drop(&mut self) {
        self.inner.receiver_gone();
    }
}

/// # Safety
/// `element` describes a live value at `value`.
unsafe fn drop_value(element: Element, value: *const u8) {
    if let Some(drop_fn) = element.drop_fn {
        // SAFETY: the caller guarantees `value` points to one live element.
        unsafe { drop_fn(value.cast_mut()) };
    }
}

/// [`drop_value`] in a task that is unwinding, whose drop glue would otherwise
/// return at its first call.
///
/// # Safety
/// As [`drop_value`].
unsafe fn drop_unwinding(element: Element, value: *const u8) {
    crate::locals::enter_cleanup();
    // SAFETY: the caller's guarantee is the same.
    unsafe { drop_value(element, value) };
    crate::locals::leave_cleanup();
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static QUEUED_DROPS: AtomicUsize = AtomicUsize::new(0);
    static CLOSED_SEND_DROPS: AtomicUsize = AtomicUsize::new(0);
    static ALIGNED: AtomicUsize = AtomicUsize::new(0);

    unsafe extern "C" fn count_queued(_: *mut u8) {
        QUEUED_DROPS.fetch_add(1, Ordering::SeqCst);
    }

    unsafe extern "C" fn count_closed_send(_: *mut u8) {
        CLOSED_SEND_DROPS.fetch_add(1, Ordering::SeqCst);
    }

    unsafe extern "C" fn check_alignment(ptr: *mut u8) {
        if (ptr as usize).is_multiple_of(64) {
            ALIGNED.fetch_add(1, Ordering::SeqCst);
        }
    }

    fn i64_channel(runtime: &Runtime, capacity: usize, align: usize, drop_fn: Option<ValueDrop>) -> (Sender, Receiver) {
        channel(runtime, capacity, 8, align, drop_fn)
    }

    #[test]
    fn a_value_with_room_is_moved_in_and_out() {
        let runtime = Runtime::new(1);
        let (tx, rx) = i64_channel(&runtime, 4, 8, None);
        let value = 7i64;
        // SAFETY: `value` is one readable element.
        assert!(unsafe { tx.send((&value as *const i64).cast()) });
        let mut received = 0i64;
        // SAFETY: `received` is one writable element.
        assert!(unsafe { rx.recv((&mut received as *mut i64).cast()) });
        assert_eq!(received, 7);
    }

    #[test]
    fn closing_the_sender_keeps_queued_values_receivable_then_recv_fails() {
        let runtime = Runtime::new(1);
        let (tx, rx) = i64_channel(&runtime, 4, 8, None);
        for value in [1i64, 2] {
            // SAFETY: `value` is one readable element.
            assert!(unsafe { tx.send((&value as *const i64).cast()) });
        }
        tx.close();
        let mut first = 0i64;
        let mut second = 0i64;
        let mut third = 0i64;
        // SAFETY: each out-pointer is one writable element.
        unsafe {
            assert!(rx.recv((&mut first as *mut i64).cast()));
            assert!(rx.recv((&mut second as *mut i64).cast()));
            assert!(!rx.recv((&mut third as *mut i64).cast()));
        }
        assert_eq!((first, second), (1, 2));
    }

    #[test]
    fn dropping_the_receiver_drops_queued_values() {
        let runtime = Runtime::new(1);
        let (tx, rx) = i64_channel(&runtime, 8, 8, Some(count_queued));
        for value in [1i64, 2, 3] {
            // SAFETY: `value` is one readable element.
            assert!(unsafe { tx.send((&value as *const i64).cast()) });
        }
        drop(rx);
        assert_eq!(QUEUED_DROPS.load(Ordering::SeqCst), 3);
    }

    #[test]
    fn a_send_after_the_receiver_is_gone_drops_the_value_once() {
        let runtime = Runtime::new(1);
        let (tx, rx) = i64_channel(&runtime, 8, 8, Some(count_closed_send));
        drop(rx);
        let value = 4i64;
        // SAFETY: `value` is one readable element.
        assert!(!unsafe { tx.send((&value as *const i64).cast()) });
        assert_eq!(CLOSED_SEND_DROPS.load(Ordering::SeqCst), 1);
    }

    #[test]
    fn a_queued_value_sits_at_its_types_alignment() {
        let runtime = Runtime::new(1);
        let (tx, rx) = i64_channel(&runtime, 8, 64, Some(check_alignment));
        let value = 9i64;
        // SAFETY: `value` is one readable element.
        assert!(unsafe { tx.send((&value as *const i64).cast()) });
        drop(rx);
        assert_eq!(ALIGNED.load(Ordering::SeqCst), 1);
    }

    #[test]
    fn the_ring_wraps_without_reordering() {
        let runtime = Runtime::new(1);
        let (tx, rx) = i64_channel(&runtime, 2, 8, None);
        for value in [1i64, 2] {
            // SAFETY: `value` is one readable element.
            assert!(unsafe { tx.send((&value as *const i64).cast()) });
        }
        let mut out = 0i64;
        // SAFETY: `out` is one writable element.
        unsafe { assert!(rx.recv((&mut out as *mut i64).cast())) };
        assert_eq!(out, 1);
        let value = 3i64;
        // SAFETY: the channel has room for one value again.
        assert!(unsafe { tx.send((&value as *const i64).cast()) });
        // SAFETY: each `recv` writes one element.
        unsafe {
            assert!(rx.recv((&mut out as *mut i64).cast()));
            assert_eq!(out, 2);
            assert!(rx.recv((&mut out as *mut i64).cast()));
            assert_eq!(out, 3);
        }
    }
}
