//! Type-erased `extern "C"` FFI surface over `paco-runtime`, callable from
//! natively compiled Paco code (`paco-codegen-cranelift`). `paco-runtime`'s
//! own public API is generic over `T`; native codegen has no generics at
//! the machine-code level, so every value crossing this boundary — a
//! `spawn` thunk's captures, a task's result, a channel element —
//! is raw bytes. The caller (generated code,
//! which knows every Paco type's exact layout from `paco-mir::layout`)
//! allocates and owns any buffer it passes in; these functions treat it as
//! opaque.
//!
//! Every handle is an `Arc` raw pointer: `paco_rt_*_retain` adds an owner,
//! `paco_rt_*_release` drops one, and the last release frees the handle.

use std::num::NonZeroUsize;
use std::sync::{Arc, OnceLock};

use paco_runtime::select::{Arm, Limit, select};

mod autodiff;
mod env;
#[cfg(unix)]
mod fd;
mod fs;
mod helpers;
mod math;
#[cfg(all(target_os = "linux", target_arch = "x86_64", any(target_env = "musl", test)))]
mod memcpy;
mod net;
mod os_error;
mod panic;
mod process;
mod scope;
mod stdin;
mod time;
mod tls;
mod trace;
pub use env::*;
#[cfg(unix)]
pub use fd::*;
pub use fs::*;
pub use helpers::*;
pub use net::*;
pub use os_error::{paco_rt_os_error_kind, paco_rt_os_error_message};
pub use panic::*;
pub use process::*;
pub use scope::*;
pub use stdin::*;
pub use time::*;

static RUNTIME: OnceLock<paco_runtime::Runtime> = OnceLock::new();

/// What `PACO_BLOCKING_THREADS` says, when it is set.
static BLOCKING_THREADS: OnceLock<NonZeroUsize> = OnceLock::new();

/// The process-global runtime. The first call starts its threads, so a program
/// that never needs it doesn't pay for them.
fn runtime() -> &'static paco_runtime::Runtime {
    RUNTIME.get_or_init(|| {
        let worker_count = std::thread::available_parallelism().map_or(1, |count| count.get());
        let mut runtime = paco_runtime::Runtime::new(worker_count);
        if let Some(&threads) = BLOCKING_THREADS.get() {
            runtime.limit_blocking(threads);
        }
        runtime
    })
}

/// The runtime, if something has needed it.
fn started_runtime() -> Option<&'static paco_runtime::Runtime> {
    RUNTIME.get()
}

/// Reads the environment variables that set up the runtime. [`paco_rt_main`]
/// calls it before the program's `main` runs. Ends the process with status 2
/// when `PACO_TASK_STACK` isn't a valid stack size or `PACO_BLOCKING_THREADS` a
/// positive number.
#[unsafe(no_mangle)]
pub extern "C" fn paco_rt_init() {
    if let Some(size) = std::env::var_os("PACO_TASK_STACK")
        && let Err(error) = paco_runtime::set_stack_size(&size)
    {
        eprintln!("PACO_TASK_STACK: {error}");
        std::process::exit(2);
    }
    if let Some(threads) = std::env::var_os("PACO_BLOCKING_THREADS") {
        let Some(threads) = threads.to_str().and_then(|threads| threads.parse().ok()) else {
            eprintln!("PACO_BLOCKING_THREADS: not a positive number of threads");
            std::process::exit(2);
        };
        let _ = BLOCKING_THREADS.set(threads);
    }
}

/// An owned, 16-byte-aligned byte buffer — safely over-aligned for every
/// layout `paco-mir::layout` produces today (max alignment 8, for
/// `i64`/`u64`/`f64`/pointers), without hand-rolled `std::alloc`
/// bookkeeping. Backed by `Vec<u128>` so it is `Send` for free.
struct Bytes(Vec<u128>);

impl Bytes {
    fn zeroed(len: usize) -> Self {
        Self(vec![0u128; len.div_ceil(16)])
    }

    fn as_mut_ptr(&mut self) -> *mut u8 {
        self.0.as_mut_ptr().cast()
    }

    fn as_ptr(&self) -> *const u8 {
        self.0.as_ptr().cast()
    }
}

// ---------------------------------------------------------------------
// spawn / join
// ---------------------------------------------------------------------

pub struct JoinHandleOpaque(paco_runtime::JoinHandle<Bytes>);

/// Null when the caller was cancelled while the scope's limit was reached: it
/// is unwinding, so its compiled code never reads the handle.
fn into_opaque(handle: paco_runtime::JoinHandle<Bytes>) -> *mut JoinHandleOpaque {
    if paco_runtime::unwinding() {
        return std::ptr::null_mut();
    }
    Arc::into_raw(Arc::new(JoinHandleOpaque(handle))).cast_mut()
}

/// Spawns `thunk` as a real task on the scheduler, in the scope given to
/// [`paco_rt_scope_select`] just before, else in the current one.
///
/// `thunk` is `"C-unwind"`, not plain `"C"`: `paco_runtime::spawn`'s body
/// already wraps its closure in `catch_unwind` to turn a panicking task into
/// `Err(TaskPanic)` rather than tearing down the whole scheduler (see
/// `paco-runtime::join::spawn`) — plain `"C"` makes unwinding across the
/// call an abort by definition (Rust's FFI-unwind safety rule), which would
/// defeat that entirely. Cranelift-generated callees never actually unwind
/// (a compiled trap kills the process directly, independent of this
/// declared ABI), so this costs real compiled code nothing; it only matters
/// for a thunk that can genuinely panic, such as this crate's own Rust-only
/// ABI tests.
///
/// # Safety
/// `thunk` must be a valid function pointer that reads at most
/// `captures_len` bytes from its first argument and writes exactly
/// `result_len` bytes to its second argument before returning (or panics,
/// per the ABI note above). `captures` must point to `captures_len` valid,
/// readable bytes for the duration of this call (they are copied out
/// before it returns).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_spawn(
    thunk: unsafe extern "C-unwind" fn(*const u8, *mut u8),
    captures: *const u8,
    captures_len: usize,
    result_len: usize,
) -> *mut JoinHandleOpaque {
    let mut captures_buf = Bytes::zeroed(captures_len);
    if captures_len > 0 {
        // SAFETY: the caller guarantees `captures` points to `captures_len`
        // readable bytes; `captures_buf` is a fresh buffer at least that long.
        unsafe { std::ptr::copy_nonoverlapping(captures, captures_buf.as_mut_ptr(), captures_len) };
    }
    let handle = paco_runtime::spawn_selected(runtime(), move || {
        let mut result_buf = Bytes::zeroed(result_len);
        let captures_ptr = if captures_len == 0 { std::ptr::null() } else { captures_buf.as_ptr() };
        // SAFETY: the caller guarantees `thunk` reads at most `captures_len`
        // bytes of its first argument and writes exactly `result_len` bytes to
        // its second: `captures_buf` and `result_buf` hold that many and live
        // until it returns.
        unsafe { thunk(captures_ptr, result_buf.as_mut_ptr()) };
        result_buf
    });
    into_opaque(handle)
}

/// [`paco_rt_spawn`], but runs `thunk` on the blocking pool.
///
/// # Safety
/// Same contract as [`paco_rt_spawn`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_spawn_blocking(
    thunk: unsafe extern "C-unwind" fn(*const u8, *mut u8),
    captures: *const u8,
    captures_len: usize,
    result_len: usize,
) -> *mut JoinHandleOpaque {
    let mut captures_buf = Bytes::zeroed(captures_len);
    if captures_len > 0 {
        // SAFETY: the caller guarantees `captures` points to `captures_len`
        // readable bytes; `captures_buf` is a fresh buffer at least that long.
        unsafe { std::ptr::copy_nonoverlapping(captures, captures_buf.as_mut_ptr(), captures_len) };
    }
    let handle = runtime().spawn_blocking(move || {
        let mut result_buf = Bytes::zeroed(result_len);
        let captures_ptr = if captures_len == 0 { std::ptr::null() } else { captures_buf.as_ptr() };
        // SAFETY: the caller guarantees `thunk` reads at most `captures_len`
        // bytes of its first argument and writes exactly `result_len` bytes to
        // its second: `captures_buf` and `result_buf` hold that many and live
        // until it returns.
        unsafe { thunk(captures_ptr, result_buf.as_mut_ptr()) };
        result_buf
    });
    into_opaque(handle)
}

/// Blocks until `handle`'s task finishes, filling `result_out` with
/// `result_len` bytes on success. Returns `0` on success, `1` if the task
/// panicked and `2` if it was cancelled, with the message written to
/// `message_out` when it is not null (`result_out` is left unwritten). When the
/// caller itself is cancelled, it is unwinding on return and nothing is
/// written. `handle` stays owned by the caller.
///
/// # Safety
/// `handle` must be a live pointer previously returned by
/// [`paco_rt_spawn`], `result_len` must not exceed the `result_len` it was
/// spawned with, `result_out` must point to at least `result_len` valid,
/// writable bytes, and `message_out` must be null or writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_join(
    handle: *mut JoinHandleOpaque,
    result_out: *mut u8,
    result_len: usize,
    message_out: *mut PacoStr,
) -> i32 {
    // SAFETY: the caller guarantees `handle` is a live handle.
    let handle = unsafe { &*handle };
    let result = handle.0.join();
    if paco_runtime::unwinding() {
        return 2;
    }
    match result {
        Ok(bytes) => {
            if result_len > 0 {
                // SAFETY: `bytes` holds at least the `result_len` the task was
                // spawned with, which the caller guarantees is no less than
                // this one, and that `result_out` has room for it; the task's
                // buffer and the caller's memory are distinct.
                unsafe { std::ptr::copy_nonoverlapping(bytes.as_ptr(), result_out, result_len) };
            }
            0
        }
        Err(panic) => {
            if !message_out.is_null() {
                // SAFETY: `message_out` is non-null, and the caller guarantees
                // it is then writable; nothing else refers to it here.
                write_str(unsafe { &mut *message_out }, panic.message.as_bytes());
            }
            if panic.cancelled { 2 } else { 1 }
        }
    }
}

// ---------------------------------------------------------------------
// channels
// ---------------------------------------------------------------------

pub struct SenderOpaque(paco_runtime::raw_channel::Sender);
pub struct ReceiverOpaque(paco_runtime::raw_channel::Receiver);

/// Writes the new pair's handles through `sender_out`/`receiver_out` rather
/// than returning a 2-pointer struct by value: a small `repr(C)` struct
/// return crosses into ABI territory (register- vs. memory-class
/// decomposition) that `paco-mir`/`paco-codegen-cranelift` have no need to
/// model elsewhere in this FFI surface — every other multi-output entry
/// point here (`paco_rt_join`, `paco_rt_recv`) already writes through an
/// output pointer instead, so this keeps the whole surface one convention.
///
/// # Safety
/// `sender_out` and `receiver_out` must point to valid, writable pointer-
/// sized storage; `drop_fn`, when non-null, must be a function that drops
/// one live `element_size`-byte value in place.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_channel(
    capacity: usize,
    element_size: usize,
    element_align: usize,
    drop_fn: Option<paco_runtime::raw_channel::ValueDrop>,
    sender_out: *mut *mut SenderOpaque,
    receiver_out: *mut *mut ReceiverOpaque,
) {
    let (sender, receiver) =
        paco_runtime::raw_channel::channel(runtime(), capacity, element_size, element_align, drop_fn);
    // SAFETY: the caller guarantees both out-pointers are writable
    // pointer-sized storage.
    unsafe {
        *sender_out = Arc::into_raw(Arc::new(SenderOpaque(sender))).cast_mut();
        *receiver_out = Arc::into_raw(Arc::new(ReceiverOpaque(receiver))).cast_mut();
    }
}

/// Moves the `element_size` bytes at `value` into `sender`. Returns `0` on
/// success, `1` if the channel is closed; the value is dropped here either
/// way, so the caller must not drop it again.
///
/// # Safety
/// `sender` must be a live pointer from [`paco_rt_channel`], and `value`
/// must point to the channel's element size in valid, readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_send(sender: *mut SenderOpaque, value: *const u8) -> i32 {
    // SAFETY: the caller guarantees `sender` is a live handle, whose `Arc`
    // keeps it alive for this call.
    let sender = unsafe { &*sender };
    // SAFETY: the caller guarantees `value` points to one live element.
    i32::from(!unsafe { sender.0.send(value) })
}

/// Receives one value into `value_out`. Returns `0` on success, `1` if the
/// channel is closed and empty.
///
/// # Safety
/// `receiver` must be a live pointer from [`paco_rt_channel`], and
/// `value_out` must point to at least the channel's element size in valid,
/// writable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_recv(receiver: *mut ReceiverOpaque, value_out: *mut u8) -> i32 {
    // SAFETY: the caller guarantees `receiver` is a live handle, whose `Arc`
    // keeps it alive for this call.
    let receiver = unsafe { &*receiver };
    // SAFETY: the caller guarantees `value_out` is writable for one element.
    i32::from(!unsafe { receiver.0.recv(value_out) })
}

/// # Safety
/// `sender` must be a live pointer from [`paco_rt_channel`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_sender_close(sender: *mut SenderOpaque) {
    // SAFETY: the caller guarantees `sender` is a live handle.
    unsafe { &*sender }.0.close();
}

/// # Safety
/// `receiver` must be a live pointer from [`paco_rt_channel`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_receiver_close(receiver: *mut ReceiverOpaque) {
    // SAFETY: the caller guarantees `receiver` is a live handle.
    unsafe { &*receiver }.0.close();
}

/// One channel arm of [`paco_rt_select`]: three words.
#[repr(C)]
pub struct SelectArmRaw {
    /// [`SELECT_RECV`] or [`SELECT_SEND`]. In the arm that ran it becomes the
    /// status that `paco_rt_recv` or `paco_rt_send` would have returned.
    kind: i64,
    /// The `ReceiverOpaque` or `SenderOpaque`.
    channel: *mut std::ffi::c_void,
    /// Where a received value goes, or the value to send.
    value: *mut u8,
}

const SELECT_RECV: i64 = 0;
const SELECT_SEND: i64 = 1;

/// Runs one of `count` arms, waiting up to `timeout_ns` for one that can
/// proceed (`-1` for no limit, `0` to try once). Returns its index, or `count`
/// when none could. Only the value of the arm that ran is moved.
///
/// # Safety
/// `arms` must point to `count` arms, or may be anything when `count` is zero.
/// Each one's `channel` must be a live handle of its `kind`, and its `value`
/// must point to what `paco_rt_recv` or `paco_rt_send` asks for.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_select(arms: *mut SelectArmRaw, count: i64, timeout_ns: i64) -> i64 {
    let arms: &mut [SelectArmRaw] = match count {
        0 => &mut [],
        // SAFETY: the caller guarantees `count` arms, which only this call uses.
        _ => unsafe { std::slice::from_raw_parts_mut(arms, count as usize) },
    };
    let operations: Vec<Arm<'_>> = arms
        .iter()
        .map(|arm| {
            if arm.kind == SELECT_SEND {
                // SAFETY: the caller guarantees a live handle of this kind.
                Arm::Send(unsafe { &(*arm.channel.cast::<SenderOpaque>()).0 }, arm.value)
            } else {
                debug_assert_eq!(arm.kind, SELECT_RECV);
                // SAFETY: as above.
                Arm::Recv(unsafe { &(*arm.channel.cast::<ReceiverOpaque>()).0 }, arm.value)
            }
        })
        .collect();
    let limit = match timeout_ns {
        0 => Limit::TryOnce,
        1.. => Limit::After(std::time::Duration::from_nanos(timeout_ns.unsigned_abs())),
        _ => Limit::None,
    };
    // SAFETY: the caller guarantees each arm's value pointer.
    match unsafe { select(runtime(), &operations, limit) } {
        Some((index, moved)) => {
            arms[index].kind = i64::from(!moved);
            index as i64
        }
        None => count,
    }
}

// ---------------------------------------------------------------------
// the locks of `Mutex` and `RwLock`
// ---------------------------------------------------------------------

/// Takes the lock at `word`, shared when `exclusive` is 0, suspending the task
/// until it is free. Returns 1 if the cell is poisoned, else 0; the caller
/// holds the lock either way.
///
/// # Safety
/// `word` must be the aligned lock word of a live cell, which only atomic
/// operations touch, and stay alive until the lock is given back.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_cell_lock(word: *mut u64, exclusive: i64) -> i64 {
    use paco_runtime::Access;
    // SAFETY: the caller guarantees an aligned, live word under atomic access.
    let word = unsafe { std::sync::atomic::AtomicU64::from_ptr(word) };
    let access = if exclusive == 0 { Access::Shared } else { Access::Exclusive };
    i64::from(runtime().lock_cell(word, access))
}

/// Gives back the lock at `word`: 0 a shared one, 1 an exclusive one, 2 an
/// exclusive one, poisoning the cell, 3 an exclusive one, clearing the poison.
///
/// # Safety
/// As [`paco_rt_cell_lock`], and the caller holds the lock that way.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_cell_unlock(word: *mut u64, unlock: i64) {
    use paco_runtime::{Access, Poison};
    // SAFETY: as in `paco_rt_cell_lock`.
    let word = unsafe { std::sync::atomic::AtomicU64::from_ptr(word) };
    let (access, poison) = match unlock {
        0 => (Access::Shared, Poison::Keep),
        1 => (Access::Exclusive, Poison::Keep),
        2 => (Access::Exclusive, Poison::Set),
        _ => (Access::Exclusive, Poison::Clear),
    };
    paco_runtime::unlock_cell(word, access, poison);
}

// ---------------------------------------------------------------------
// ownership
// ---------------------------------------------------------------------

macro_rules! refcounted {
    ($opaque:ty, $retain:ident, $release:ident) => {
        /// # Safety
        /// `handle` must be null or a live handle of this kind.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $retain(handle: *mut $opaque) {
            if !handle.is_null() {
                // SAFETY: a non-null handle is, by the caller's guarantee, a
                // live pointer from `Arc::into_raw` of this type.
                unsafe { Arc::increment_strong_count(handle.cast_const()) };
            }
        }

        /// # Safety
        /// `handle` must be null or a live handle of this kind; the caller
        /// gives up its ownership.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $release(handle: *mut $opaque) {
            if !handle.is_null() {
                // SAFETY: a non-null handle is, by the caller's guarantee, a
                // live pointer from `Arc::into_raw` of this type, and the
                // caller gives up the one strong count this drops.
                unsafe { drop(Arc::from_raw(handle.cast_const())) };
            }
        }
    };
}

refcounted!(JoinHandleOpaque, paco_rt_join_handle_retain, paco_rt_join_handle_release);
refcounted!(SenderOpaque, paco_rt_sender_retain, paco_rt_sender_release);
refcounted!(ReceiverOpaque, paco_rt_receiver_retain, paco_rt_receiver_release);
refcounted!(ListenerOpaque, paco_rt_tcp_listener_retain, paco_rt_tcp_listener_release);
refcounted!(StreamOpaque, paco_rt_tcp_stream_retain, paco_rt_tcp_stream_release);

#[cfg(test)]
mod tests {
    #[test]
    fn first_calls_at_the_same_time_get_one_runtime() {
        let start = std::sync::Barrier::new(8);
        let address = || {
            start.wait();
            std::ptr::from_ref(crate::runtime()).addr()
        };
        std::thread::scope(|scope| {
            let threads: Vec<_> = (0..8).map(|_| scope.spawn(address)).collect();
            let found: Vec<_> = threads.into_iter().map(|thread| thread.join().expect("no panic")).collect();
            assert!(found.windows(2).all(|pair| pair[0] == pair[1]), "{found:?}");
        });
    }
}
