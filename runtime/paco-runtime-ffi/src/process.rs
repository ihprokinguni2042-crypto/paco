//! The intrinsics behind `stdlib::process`. A command arrives as two
//! `&[]string`, the program with its arguments and the variables as name,
//! value, name, value, plus the directory and the text for stdin, which
//! count only when their bit is set in `options`.

use std::ffi::c_void;
use std::io::{self, ErrorKind, Write};
use std::process::{ChildStdin, Command, ExitStatus, Output, Stdio};

use crate::helpers::{PacoStr, flush_stdout, into_paco_bytes, path_of};
use crate::net::finish;
use crate::os_error::{INVALID_ARGUMENT, INVALID_VARIABLE, STDIN_WITH_REPLACE, code_of};

const HAS_DIR: i64 = 1;
const HAS_STDIN: i64 = 2;
const CAPTURE: i64 = 4;

/// The text of each element of the `[]string` that `list` describes.
///
/// # Safety
/// `list` must point to a valid `[]string` descriptor.
unsafe fn strings(list: *const PacoStr) -> Result<Vec<String>, i64> {
    // SAFETY: the caller guarantees `list` points to a valid descriptor.
    let PacoStr { ptr, len } = unsafe { *list };
    (0..usize::try_from(len).unwrap_or(0))
        // SAFETY: `index < len`, so the element is a valid `string`.
        .map(|index| match std::str::from_utf8(unsafe { (*ptr.cast::<PacoStr>().add(index)).bytes() }) {
            Ok(text) if !text.contains('\0') => Ok(text.to_string()),
            _ => Err(INVALID_ARGUMENT),
        })
        .collect()
}

/// The command the intrinsics' arguments describe, with none of its streams
/// set.
///
/// # Safety
/// `words` and `variables` must point to valid `[]string` descriptors, and
/// `dir` to a valid `PacoStr`.
unsafe fn command(
    words: *const PacoStr,
    variables: *const PacoStr,
    dir: *const PacoStr,
    options: i64,
) -> Result<Command, i64> {
    // SAFETY: the caller guarantees both are valid `[]string` descriptors.
    let (words, variables) = unsafe { (strings(words)?, strings(variables)?) };
    let (program, args) = words.split_first().ok_or(INVALID_ARGUMENT)?;
    // Unix would look for a relative program in the new directory, and
    // Windows in this process's.
    let is_path = program.contains(std::path::is_separator);
    let mut command = if options & HAS_DIR != 0 && is_path {
        Command::new(std::path::absolute(program).map_err(|error| code_of(&error))?)
    } else {
        Command::new(program)
    };
    command.args(args);
    for variable in variables.chunks_exact(2) {
        if variable[0].is_empty() || variable[0].contains('=') {
            return Err(INVALID_VARIABLE);
        }
        command.env(&variable[0], &variable[1]);
    }
    if options & HAS_DIR != 0 {
        // SAFETY: the caller guarantees `dir` points to a valid `PacoStr`.
        command.current_dir(path_of(unsafe { (*dir).bytes() })?);
    }
    Ok(command)
}

/// Writes `text` to the child's stdin and closes it. A child that ends or
/// closes its stdin first is not an error.
fn feed(mut stdin: ChildStdin, text: &[u8]) -> io::Result<()> {
    match stdin.write_all(text) {
        Err(error) if error.kind() == ErrorKind::BrokenPipe => Ok(()),
        result => result,
    }
}

/// Keeps a write by this thread to `stdin`, once the child has closed it, an
/// error. Paco programs leave `SIGPIPE` at its default, which would end the
/// process.
#[cfg(all(unix, not(target_vendor = "apple")))]
fn ignore_sigpipe(_stdin: &ChildStdin) {
    // SAFETY: `set` is initialized by `sigemptyset` before it is read, and
    // the calls change nothing but this thread's signal mask.
    unsafe {
        let mut set = std::mem::zeroed();
        libc::sigemptyset(&mut set);
        libc::sigaddset(&mut set, libc::SIGPIPE);
        libc::pthread_sigmask(libc::SIG_BLOCK, &set, std::ptr::null_mut());
    }
}

/// As above. macOS sends the signal to the process, not to the thread that
/// wrote, so another thread would take it: the pipe itself must not raise it.
#[cfg(target_vendor = "apple")]
fn ignore_sigpipe(stdin: &ChildStdin) {
    /// From `<sys/fcntl.h>`; the `libc` crate has no constant for it.
    const F_SETNOSIGPIPE: libc::c_int = 73;
    // SAFETY: `stdin` is an open descriptor, and the call changes only its flags.
    unsafe { libc::fcntl(std::os::fd::AsRawFd::as_raw_fd(stdin), F_SETNOSIGPIPE, 1) };
}

#[cfg(not(unix))]
fn ignore_sigpipe(_stdin: &ChildStdin) {}

/// Runs `command` to its end, feeding `stdin` from a second thread so that a
/// child that writes before it has read everything doesn't wait forever.
fn run(mut command: Command, stdin: Option<Vec<u8>>, capture: bool) -> io::Result<Output> {
    if capture {
        command.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    }
    if stdin.is_some() {
        command.stdin(Stdio::piped());
    }
    let mut child = command.spawn()?;
    let input = child.stdin.take().zip(stdin);
    std::thread::scope(|scope| {
        let feeder = input.map(|(pipe, text)| {
            scope.spawn(move || {
                ignore_sigpipe(&pipe);
                feed(pipe, &text)
            })
        });
        let output = child.wait_with_output();
        feeder.map_or(Ok(Ok(())), |feeder| feeder.join()).unwrap_or_else(|_| Err(ErrorKind::Other.into()))?;
        output
    })
}

/// What `stdlib::process` reads as `(i64, i64, []u8, []u8)`.
#[repr(C)]
pub struct Finished {
    /// 0 when `value` is an exit code, 1 when it is the signal that ended
    /// the program.
    ended_by: i64,
    value: i64,
    stdout: PacoStr,
    stderr: PacoStr,
}

#[cfg(unix)]
fn signal(status: ExitStatus) -> Option<i32> {
    std::os::unix::process::ExitStatusExt::signal(&status)
}

#[cfg(not(unix))]
fn signal(_status: ExitStatus) -> Option<i32> {
    None
}

/// Runs a program and waits for it on the blocking pool, which suspends only
/// the calling task. Cancelling the task doesn't end the wait.
///
/// # Safety
/// `words` and `variables` must point to valid `[]string` descriptors, `dir`
/// and `stdin` to valid `PacoStr`s, and `out` to the payload of a writable
/// `Result<(i64, i64, []u8, []u8), i64>`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_process_run(
    words: *const PacoStr,
    variables: *const PacoStr,
    dir: *const PacoStr,
    stdin: *const PacoStr,
    options: i64,
    out: *mut c_void,
) -> i32 {
    let run = || -> Result<Finished, i64> {
        // SAFETY: the caller upholds `command`'s contract.
        let command = unsafe { command(words, variables, dir, options)? };
        // SAFETY: the caller guarantees `stdin` points to a valid `PacoStr`.
        let stdin = (options & HAS_STDIN != 0).then(|| unsafe { (*stdin).bytes() }.to_vec());
        flush_stdout();
        let output = crate::runtime()
            .run_blocking(move || run(command, stdin, options & CAPTURE != 0))
            .join_through()
            .unwrap_or_else(|_| Err(ErrorKind::Other.into()))
            .map_err(|error| code_of(&error))?;
        let signal = signal(output.status);
        Ok(Finished {
            ended_by: i64::from(signal.is_some()),
            value: signal.or(output.status.code()).unwrap_or_default().into(),
            stdout: into_paco_bytes(output.stdout),
            stderr: into_paco_bytes(output.stderr),
        })
    };
    // SAFETY: the caller guarantees `out` is the payload of a writable result.
    unsafe { finish(run(), out) }
}

/// Replaces this process with `command`; returns only when that fails.
#[cfg(unix)]
fn replace(mut command: Command) -> io::Error {
    std::os::unix::process::CommandExt::exec(&mut command)
}

/// Windows can't replace a process: runs `command` and exits with its code.
#[cfg(not(unix))]
fn replace(mut command: Command) -> io::Error {
    match command.status() {
        Ok(status) => std::process::exit(status.code().unwrap_or(1)),
        Err(error) => error,
    }
}

/// Replaces this process with a program and returns an error code when it
/// can't.
///
/// # Safety
/// `words` and `variables` must point to valid `[]string` descriptors, and
/// `dir` to a valid `PacoStr`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn paco_rt_process_replace(
    words: *const PacoStr,
    variables: *const PacoStr,
    dir: *const PacoStr,
    options: i64,
) -> i64 {
    if options & HAS_STDIN != 0 {
        return STDIN_WITH_REPLACE;
    }
    // SAFETY: the caller upholds `command`'s contract.
    match unsafe { command(words, variables, dir, options) } {
        Ok(command) => {
            flush_stdout();
            code_of(&replace(command))
        }
        Err(code) => code,
    }
}
