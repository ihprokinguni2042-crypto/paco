//! The TCP intrinsics behind `stdlib::net`. A fallible one returns 1 and
//! writes its value where the caller's `Result<T, i64>` keeps its payload,
//! or returns 0 and writes an error code there: both variants put their one
//! field at the same offset. A positive code is the OS error number; the
//! negative ones are shared with `stdlib::io` and described by
//! `paco_rt_os_error_kind` and `paco_rt_os_error_message`.

use std::ffi::c_void;
use std::io::{self, ErrorKind, Read, Write};
use std::net::{IpAddr, SocketAddr, TcpListener, TcpStream, ToSocketAddrs};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::{Duration, Instant};

use paco_runtime::{Signal, Wake};
use socket2::{Domain, Protocol, Socket, Type};

use crate::helpers::{PacoStr, into_paco_bytes, write_str};
use crate::os_error::{
    CANCELLED, CLOSED, EMPTY_HOST, INVALID_ADDRESS, INVALID_CONNECT_PORT, INVALID_PORT, INVALID_UTF8,
    NAME_NOT_RESOLVED, NEGATIVE_LENGTH, TLS_STARTED, WRITE_ZERO, code_of,
};
use crate::tls::Session;

pub struct ListenerOpaque {
    listener: TcpListener,
    port: u16,
    closed: Signal,
}

pub struct StreamOpaque {
    stream: TcpStream,
    /// The start of a character a `read_string` read only part of.
    pending: Mutex<Vec<u8>>,
    /// When everything done on the stream has to be over.
    deadline: Mutex<Option<Instant>>,
    closed: Signal,
    /// Set by `start_tls`, the one function that names a session's type: a
    /// program that doesn't call it links no cryptography.
    tls: OnceLock<Box<dyn Session>>,
}

impl StreamOpaque {
    fn new(stream: TcpStream) -> Self {
        // Without this, the second of two small writes can wait 40 ms for the
        // peer to acknowledge the first. A socket that refuses it still works.
        let _ = stream.set_nodelay(true);
        Self {
            stream,
            pending: Mutex::new(Vec::new()),
            deadline: Mutex::new(None),
            closed: Signal::new(),
            tls: OnceLock::new(),
        }
    }

    fn close(&self) {
        if self.closed.fired() {
            return;
        }
        if let Some(tls) = self.tls.get() {
            tls.close(&self.stream);
        }
        self.closed.fire();
        // A connection the peer has already closed has nothing to shut down.
        let _ = self.stream.shutdown(std::net::Shutdown::Both);
    }

    fn into_handle(self) -> *const Self {
        Arc::into_raw(Arc::new(self))
    }

    /// Runs `attempt` on the socket until it stops failing with `WouldBlock`,
    /// suspending only the calling task while the socket isn't ready for
    /// `interest`.
    pub(crate) fn retry<T>(
        &self,
        interest: Interest,
        attempt: impl FnMut(&TcpStream) -> io::Result<T>,
    ) -> Result<T, i64> {
        let deadline = *self.deadline.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        retry(&self.stream, interest, deadline, &self.closed, attempt)
    }
}

impl Drop for StreamOpaque {
    fn drop(&mut self) {
        if let Some(tls) = self.tls.get() {
            tls.close(&self.stream);
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Interest {
    Read,
    Write,
}

/// Runs `attempt` until it stops failing with `WouldBlock`, suspending only
/// the calling task while the socket isn't ready for `interest`. An attempt
/// that starts after `deadline`, or once `closed` has fired, isn't made.
fn retry<S: paco_runtime::Source, T>(
    socket: &S,
    interest: Interest,
    deadline: Option<Instant>,
    closed: &Signal,
    mut attempt: impl FnMut(&S) -> io::Result<T>,
) -> Result<T, i64> {
    if paco_runtime::check_cancelled() {
        return Err(CANCELLED);
    }
    loop {
        if closed.fired() {
            return Err(CLOSED);
        }
        if deadline.is_some_and(|at| at <= Instant::now()) {
            return Err(timed_out());
        }
        match attempt(socket) {
            Ok(value) => return Ok(value),
            Err(error) if error.kind() == ErrorKind::Interrupted => {}
            Err(error) if error.kind() == ErrorKind::WouldBlock => {
                let wake = match interest {
                    Interest::Read => crate::runtime().wait_readable_until(socket, deadline, Some(closed)),
                    Interest::Write => crate::runtime().wait_writable_until(socket, deadline, Some(closed)),
                };
                match wake {
                    Ok(Wake::Ready) => {}
                    Ok(Wake::TimedOut) => return Err(timed_out()),
                    Ok(Wake::Stopped) => return Err(CLOSED),
                    Ok(Wake::Cancelled) => return Err(CANCELLED),
                    Err(error) => return Err(code_of(&error)),
                }
            }
            // A close between the check above and the attempt fails the attempt.
            Err(_) if closed.fired() => return Err(CLOSED),
            Err(error) => return Err(code_of(&error)),
        }
    }
}

fn timed_out() -> i64 {
    code_of(&ErrorKind::TimedOut.into())
}

/// The instant `nanos` from now. One too far away to represent is no
/// deadline.
fn after(nanos: u64) -> Option<Instant> {
    Instant::now().checked_add(Duration::from_nanos(nanos))
}

/// # Safety
/// `out` must point to the payload of a writable `Result<T, i64>`.
pub(crate) unsafe fn finish<T>(result: Result<T, i64>, out: *mut c_void) -> i32 {
    match result {
        Ok(value) => {
            // SAFETY: the caller guarantees `out` is the payload of a
            // writable `Result<T, i64>`, which has room for a `T`.
            unsafe { out.cast::<T>().write(value) };
            1
        }
        Err(code) => {
            // SAFETY: as above; the payload also has room for the `i64`.
            unsafe { out.cast::<i64>().write(code) };
            0
        }
    }
}

pub(crate) fn paco_bytes(bytes: &[u8]) -> PacoStr {
    let mut out = PacoStr { ptr: std::ptr::null(), len: 0 };
    write_str(&mut out, bytes);
    out
}

/// Listens on `address`, an IPv4 or IPv6 literal, at `port`; 0 lets the OS
/// pick a free port.
///
/// # Safety
/// `address` must point to a valid `PacoStr`, and `out` must point to the payload of a writable `Result<TcpListener, i64>`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_tcp_listen(address: *const PacoStr, port: i64, out: *mut c_void) -> i32 {
    let listen = || -> Result<*const ListenerOpaque, i64> {
        let port = u16::try_from(port).map_err(|_| INVALID_PORT)?;
        // SAFETY: the caller guarantees `address` points to a valid `PacoStr`.
        let address = std::str::from_utf8(unsafe { (*address).bytes() }).unwrap_or_default();
        let ip = address.parse::<IpAddr>().map_err(|_| INVALID_ADDRESS)?;
        let bind = || -> io::Result<*const ListenerOpaque> {
            let listener = TcpListener::bind(SocketAddr::new(ip, port))?;
            listener.set_nonblocking(true)?;
            let port = listener.local_addr()?.port();
            Ok(Arc::into_raw(Arc::new(ListenerOpaque { listener, port, closed: Signal::new() })))
        };
        bind().map_err(|error| code_of(&error))
    };
    // SAFETY: the caller guarantees `out` is the payload of a writable result.
    unsafe { finish(listen(), out) }
}

/// The port the listener is bound to.
///
/// # Safety
/// `listener` must point to a live listener handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_tcp_port(listener: *const *const ListenerOpaque) -> i64 {
    // SAFETY: the caller guarantees `listener` points to a live handle.
    i64::from(unsafe { &**listener }.port)
}

/// Makes every `accept`, those waiting included, fail with `CLOSED`.
///
/// # Safety
/// `listener` must point to a live listener handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_tcp_stop_listening(listener: *const *const ListenerOpaque) {
    // SAFETY: the caller guarantees `listener` points to a live handle.
    unsafe { &**listener }.closed.fire();
}

/// Resolves `host` to addresses, in the order the system returns them. A
/// literal is parsed without touching the system resolver; a name is resolved
/// `getaddrinfo` on the blocking pool, so a slow DNS server never holds a
/// worker. Past `deadline` the
/// lookup goes on without the caller.
fn resolve(host: &str, port: u16, deadline: Option<Instant>) -> Result<Vec<SocketAddr>, i64> {
    if let Ok(ip) = host.parse::<IpAddr>() {
        return Ok(vec![SocketAddr::new(ip, port)]);
    }
    let host = host.to_string();
    let done = Arc::new((Signal::new(), Mutex::new(None)));
    let lookup = done.clone();
    crate::runtime().run_blocking(move || {
        let addresses = (host.as_str(), port).to_socket_addrs().map(Iterator::collect::<Vec<_>>);
        *lookup.1.lock().unwrap_or_else(std::sync::PoisonError::into_inner) = addresses.ok();
        lookup.0.fire();
    });
    match crate::runtime().wait_signal(&done.0, deadline) {
        Wake::Cancelled => return Err(CANCELLED),
        Wake::TimedOut => return Err(timed_out()),
        Wake::Ready | Wake::Stopped => {}
    }
    let addresses = done.1.lock().unwrap_or_else(std::sync::PoisonError::into_inner).take();
    addresses.filter(|addresses| !addresses.is_empty()).ok_or(NAME_NOT_RESOLVED)
}

/// Whether a non-blocking `connect` is still in progress: `EINPROGRESS` (115
/// on Linux, 36 on macOS) or `WSAEWOULDBLOCK` (10035).
fn connect_in_progress(error: &io::Error) -> bool {
    error.kind() == ErrorKind::WouldBlock || matches!(error.raw_os_error(), Some(36 | 115 | 10035))
}

/// Connects one address without holding a worker: the socket is non-blocking,
/// and the task suspends until the poller says the connect finished. The
/// result of a failed connect is read back from `SO_ERROR`.
fn connect_addr(addr: SocketAddr, deadline: Option<Instant>) -> Result<TcpStream, i64> {
    let domain = if addr.is_ipv4() { Domain::IPV4 } else { Domain::IPV6 };
    let socket = Socket::new(domain, Type::STREAM, Some(Protocol::TCP)).map_err(|error| code_of(&error))?;
    socket.set_nonblocking(true).map_err(|error| code_of(&error))?;
    match socket.connect(&addr.into()) {
        Ok(()) => {}
        Err(error) if connect_in_progress(&error) => {
            match crate::runtime().wait_writable_until(&socket, deadline, None) {
                Ok(Wake::TimedOut) => return Err(timed_out()),
                Ok(Wake::Cancelled) => return Err(CANCELLED),
                Ok(Wake::Ready | Wake::Stopped) => {}
                Err(error) => return Err(code_of(&error)),
            }
        }
        Err(error) => return Err(code_of(&error)),
    }
    if let Some(error) = socket.take_error().map_err(|error| code_of(&error))? {
        return Err(code_of(&error));
    }
    Ok(socket.into())
}

/// Opens a TCP connection to `host`, a literal or a DNS name, trying every
/// resolved address in order; the error is the last attempt's. All of it takes
/// at most `limit` nanoseconds.
///
/// # Safety
/// `host` must point to a valid `PacoStr`, and `out` to the payload of a
/// writable `Result<TcpStream, i64>`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_tcp_connect(host: *const PacoStr, port: i64, limit: u64, out: *mut c_void) -> i32 {
    let connect = || -> Result<*const StreamOpaque, i64> {
        let port = u16::try_from(port).map_err(|_| INVALID_CONNECT_PORT)?;
        if port == 0 {
            return Err(INVALID_CONNECT_PORT);
        }
        // SAFETY: the caller guarantees `host` points to a valid `PacoStr`.
        let host = unsafe { (*host).bytes() };
        let host = std::str::from_utf8(host).map_err(|_| NAME_NOT_RESOLVED)?;
        if host.is_empty() {
            return Err(EMPTY_HOST);
        }
        let deadline = after(limit);
        let mut last = NAME_NOT_RESOLVED;
        for addr in resolve(host, port, deadline)? {
            match connect_addr(addr, deadline) {
                Ok(stream) => return Ok(StreamOpaque::new(stream).into_handle()),
                Err(CANCELLED) => return Err(CANCELLED),
                Err(code) => last = code,
            }
        }
        Err(last)
    };
    // SAFETY: the caller guarantees `out` is the payload of a writable result.
    unsafe { finish(connect(), out) }
}

/// Waits for the next connection, suspending only the calling task.
///
/// # Safety
/// `listener` must point to a live listener handle, and `out` to the
/// payload of a writable `Result<TcpStream, i64>`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_tcp_accept(listener: *const *const ListenerOpaque, out: *mut c_void) -> i32 {
    // SAFETY: the caller guarantees `listener` points to a live handle,
    // whose `Arc` keeps it alive for this call.
    let listener = unsafe { &**listener };
    let accept = || -> Result<*const StreamOpaque, i64> {
        let (stream, _) = retry(&listener.listener, Interest::Read, None, &listener.closed, TcpListener::accept)?;
        stream.set_nonblocking(true).map_err(|error| code_of(&error))?;
        Ok(StreamOpaque::new(stream).into_handle())
    };
    // SAFETY: the caller guarantees `out` is the payload of a writable result.
    unsafe { finish(accept(), out) }
}

/// The most that one read of a socket takes, however much its caller accepts.
const READ_SIZE: usize = 64 * 1024;

/// At most `max` bytes, fewer if fewer have arrived, none at end of stream.
fn read_bytes(stream: &StreamOpaque, max: usize) -> Result<Vec<u8>, i64> {
    let mut buf = vec![0u8; max.min(READ_SIZE)];
    let n = match stream.tls.get() {
        Some(tls) => tls.read(stream, &mut buf),
        None => stream.retry(Interest::Read, |mut socket| socket.read(&mut buf)),
    };
    // A close while the socket is being read looks like the peer's end.
    if stream.closed.fired() && !matches!(n, Ok(1..)) {
        return Err(CLOSED);
    }
    let n = n?;
    buf.truncate(n);
    Ok(buf)
}

fn take_pending(stream: &StreamOpaque) -> Vec<u8> {
    std::mem::take(&mut *stream.pending.lock().unwrap_or_else(std::sync::PoisonError::into_inner))
}

/// Reads at most `max` bytes; an empty result means end of stream.
///
/// # Safety
/// `stream` must point to a live stream handle, and `out` to the payload
/// of a writable `Result<[]byte, i64>`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_tcp_read(stream: *const *const StreamOpaque, max: i64, out: *mut c_void) -> i32 {
    // SAFETY: the caller guarantees `stream` points to a live handle.
    let stream = unsafe { &**stream };
    let read = || -> Result<Vec<u8>, i64> {
        let max = usize::try_from(max).map_err(|_| NEGATIVE_LENGTH)?;
        let mut pending = take_pending(stream);
        if pending.is_empty() {
            return read_bytes(stream, max);
        }
        let rest = pending.split_off(pending.len().min(max));
        *stream.pending.lock().unwrap_or_else(std::sync::PoisonError::into_inner) = rest;
        Ok(pending)
    };
    // SAFETY: the caller guarantees `out` is the payload of a writable result.
    unsafe { finish(read().map(into_paco_bytes), out) }
}

/// Reads at most `max` bytes as UTF-8 text; an empty result means end of
/// stream. A character the read cuts short is kept for the next call, so
/// the text can run up to three bytes past `max` to finish one. Bytes that
/// aren't UTF-8 are an error once the text before them has been returned.
///
/// # Safety
/// `stream` must point to a live stream handle, and `out` to the payload
/// of a writable `Result<string, i64>`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_tcp_read_string(
    stream: *const *const StreamOpaque,
    max: i64,
    out: *mut c_void,
) -> i32 {
    // SAFETY: the caller guarantees `stream` points to a live handle.
    let stream = unsafe { &**stream };
    let read = || -> Result<Vec<u8>, i64> {
        let max = usize::try_from(max).map_err(|_| NEGATIVE_LENGTH)?;
        if max == 0 {
            return Ok(Vec::new());
        }
        let mut text = take_pending(stream);
        let mut at_end = false;
        loop {
            match std::str::from_utf8(&text) {
                Ok(_) if !text.is_empty() || at_end => return Ok(text),
                Ok(_) => {}
                // Return the whole text before an unfinished or invalid
                // character, and keep the rest for the next call.
                Err(error) if error.valid_up_to() > 0 => {
                    let rest = text.split_off(error.valid_up_to());
                    *stream.pending.lock().unwrap_or_else(std::sync::PoisonError::into_inner) = rest;
                    return Ok(text);
                }
                Err(error) if error.error_len().is_some() || at_end => return Err(INVALID_UTF8),
                // The first character is unfinished: read on.
                Err(_) => {}
            }
            let fresh = read_bytes(stream, max)?;
            at_end = fresh.is_empty();
            text.extend_from_slice(&fresh);
        }
    };
    // SAFETY: the caller guarantees `out` is the payload of a writable result.
    unsafe { finish(read().map(into_paco_bytes), out) }
}

/// Writes all of `data`, suspending only the calling task.
///
/// # Safety
/// `stream` must point to a live stream handle, `data` to a valid `[]byte`,
/// and `out` to the payload of a writable `Result<(), i64>`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_tcp_write(
    stream: *const *const StreamOpaque,
    data: *const PacoStr,
    out: *mut c_void,
) -> i32 {
    // SAFETY: the caller guarantees `stream` points to a live handle.
    let stream = unsafe { &**stream };
    // SAFETY: the caller guarantees `data` points to a valid `[]byte`.
    let bytes = unsafe { (*data).bytes() };
    let write = || -> Result<(), i64> {
        if let Some(tls) = stream.tls.get() {
            return tls.write(stream, bytes);
        }
        let mut offset = 0;
        while offset < bytes.len() {
            match stream.retry(Interest::Write, |mut socket| socket.write(&bytes[offset..]))? {
                0 => return Err(WRITE_ZERO),
                n => offset += n,
            }
        }
        Ok(())
    };
    // SAFETY: the caller guarantees `out` is the payload of a writable result.
    unsafe { finish(write(), out) }
}

/// Everything done on the stream from now on has to end within `limit`
/// nanoseconds; a negative one takes the deadline away.
///
/// # Safety
/// `stream` must point to a live stream handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_tcp_set_deadline(stream: *const *const StreamOpaque, limit: i64) {
    // SAFETY: the caller guarantees `stream` points to a live handle.
    let stream = unsafe { &**stream };
    let deadline = u64::try_from(limit).ok().and_then(after);
    *stream.deadline.lock().unwrap_or_else(std::sync::PoisonError::into_inner) = deadline;
}

/// Closes both directions and makes everything done on the stream, by the
/// tasks waiting on it too, fail with `CLOSED`.
///
/// # Safety
/// `stream` must point to a live stream handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_tcp_close(stream: *const *const StreamOpaque) {
    // SAFETY: the caller guarantees `stream` points to a live handle.
    unsafe { &**stream }.close();
}

/// Makes the connection a TLS one, as the client of the server `host`.
///
/// # Safety
/// `stream` must point to a live stream handle, `host` to a valid `PacoStr`,
/// and `out` to the payload of a writable `Result<(), i64>`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_tls_start(
    stream: *const *const StreamOpaque,
    host: *const PacoStr,
    out: *mut c_void,
) -> i32 {
    // SAFETY: the caller guarantees `stream` points to a live handle.
    let stream = unsafe { &**stream };
    // SAFETY: the caller guarantees `host` points to a valid `PacoStr`.
    let host = unsafe { (*host).bytes() };
    let start = || -> Result<(), i64> {
        // Bytes read before the handshake would be taken for encrypted ones.
        if stream.tls.get().is_some() || !take_pending(stream).is_empty() {
            return Err(TLS_STARTED);
        }
        match crate::tls::start(stream, host) {
            Ok(session) => stream.tls.set(session).map_err(|_| TLS_STARTED),
            Err(code) => {
                // Nothing meant for TLS may go out in the clear.
                stream.close();
                Err(code)
            }
        }
    };
    // SAFETY: the caller guarantees `out` is the payload of a writable result.
    unsafe { finish(start(), out) }
}

// The code's kind and message live in `paco_rt_os_error_kind` and
// `paco_rt_os_error_message`, shared with `stdlib::io`.
// `net` only uses the shared error vocabulary; the two exported functions are
// in `os_error.rs`.

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_close_during_a_read_is_not_the_peers_end() {
        crate::paco_rt_init();
        let listener = TcpListener::bind("127.0.0.1:0").expect("a listener");
        let address = listener.local_addr().expect("its address");
        for round in 0..2000 {
            let near = TcpStream::connect(address).expect("a connection");
            let _far = listener.accept().expect("its other end");
            near.set_nonblocking(true).expect("a non-blocking socket");
            let stream = Arc::new(StreamOpaque::new(near));
            let start = Arc::new(std::sync::Barrier::new(2));
            let (reader, ready) = (stream.clone(), start.clone());
            let reading = std::thread::spawn(move || {
                ready.wait();
                read_bytes(&reader, 8)
            });
            start.wait();
            for _ in 0..round % 50 {
                std::hint::spin_loop();
            }
            stream.close();
            assert_eq!(reading.join().expect("no panic"), Err(CLOSED), "round {round}");
        }
    }
}
