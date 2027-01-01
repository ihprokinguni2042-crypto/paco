//! The scopes behind the prelude's `scope`. A `Scope` holds the address this
//! module gives out, one strong count of the runtime's, from `paco_rt_scope_open`
//! to `paco_rt_scope_close`.

use std::ffi::c_void;
use std::mem::ManuallyDrop;
use std::sync::Arc;
use std::time::Duration;

use paco_runtime::Scope;

use crate::helpers::PacoStr;
use crate::net::paco_bytes;

/// Opens a scope on the calling task.
#[unsafe(no_mangle)]
pub extern "C" fn paco_rt_scope_open() -> u64 {
    Arc::into_raw(crate::runtime().open_scope()) as u64
}

/// The runtime's scope behind a Paco `Scope`, which starts with its address.
///
/// # Safety
/// `scope` must point to an open `Scope`.
unsafe fn lent(scope: *const u64) -> ManuallyDrop<Arc<Scope>> {
    // SAFETY: the caller guarantees the address of a live `Arc`'s contents, and
    // `ManuallyDrop` leaves its count alone.
    ManuallyDrop::new(unsafe { Arc::from_raw(*scope as *const Scope) })
}

/// Gives the task that the calling one starts next a stack of `bytes`.
#[unsafe(no_mangle)]
pub extern "C" fn paco_rt_next_stack(bytes: u64) {
    paco_runtime::set_next_stack_size(bytes);
}

/// Makes the calling task's next [`paco_rt_spawn`](crate::paco_rt_spawn) start
/// its task in `scope`, which reports its panic if nobody joins it.
///
/// # Safety
/// `scope` must point to an open `Scope`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_scope_select(scope: *const u64) {
    // SAFETY: the caller guarantees an open scope.
    unsafe { lent(scope) }.select();
}

/// # Safety
/// `scope` must point to an open `Scope`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_scope_limit(scope: *const u64, limit: u64) {
    // SAFETY: the caller guarantees an open scope.
    unsafe { lent(scope) }.limit(usize::try_from(limit).unwrap_or(usize::MAX));
}

/// Cancels `scope` in `nanos` nanoseconds.
///
/// # Safety
/// `scope` must point to an open `Scope`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_scope_deadline(scope: *const u64, nanos: u64) {
    // SAFETY: the caller guarantees an open scope.
    unsafe { lent(scope) }.deadline(Duration::from_nanos(nanos));
}

/// # Safety
/// `scope` must point to an open `Scope`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_scope_cancel(scope: *const u64) {
    // SAFETY: the caller guarantees an open scope.
    unsafe { lent(scope) }.cancel();
}

/// Suspends the calling task until every task of `scope` has ended. Returns 1
/// and writes the message when one of them panicked and nobody joined it.
///
/// # Safety
/// `scope` must point to an open `Scope`, and `out` point to the payload of a writable
/// `Option<string>`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_scope_wait(scope: *const u64, out: *mut c_void) -> i32 {
    // SAFETY: the caller guarantees an open scope.
    let scope = unsafe { lent(scope) };
    scope.wait();
    let Some(message) = scope.take_panic() else { return 0 };
    // SAFETY: the caller guarantees room for a `string`.
    unsafe { out.cast::<PacoStr>().write(paco_bytes(message.as_bytes())) };
    1
}

/// Ends `scope`, cancelling the tasks still in it and waiting for them.
///
/// # Safety
/// `scope` must be the address of an open scope, the innermost one on the
/// calling task, and not used again.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_scope_close(scope: u64) {
    // SAFETY: the caller guarantees an open scope and gives up its count.
    unsafe { Arc::from_raw(scope as *const Scope) }.close();
}

/// Whether the scope the calling task belongs to has been cancelled.
#[unsafe(no_mangle)]
pub extern "C" fn paco_rt_cancelled() -> i8 {
    i8::from(paco_runtime::cancelled())
}

/// What a task does before the program's code in it: a cancelled one starts
/// unwinding, and only drops what it was given.
#[unsafe(no_mangle)]
pub extern "C" fn paco_rt_start_task() {
    paco_runtime::start_task();
}
