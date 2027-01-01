//! Running a compiler or a compiled program under a deadline.
//!
//! A case that hangs must fail the run instead of blocking it, and a program
//! that spawns helpers must not leave them behind. The child therefore runs in
//! its own process group (Unix) or job object (Windows), and its standard output and error are drained by two threads
//! while this thread waits: a child that fills a pipe must not block and then
//! be reported as a hang.

use std::io::{self, Read, Write};
#[cfg(windows)]
use std::os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

#[cfg(windows)]
use windows_sys::Win32::System::JobObjects::{AssignProcessToJobObject, CreateJobObjectW, TerminateJobObject};

/// What a child produced, and whether the deadline ended it.
#[derive(Debug)]
pub struct ProcessResult {
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub status: ExitStatus,
    pub timed_out: bool,
}

impl ProcessResult {
    /// The exit status, or `None` when a signal ended the program.
    pub fn code(&self) -> Option<i32> {
        self.status.code()
    }

    /// The signal that ended the program, on Unix; `None` elsewhere or on a
    /// normal exit.
    pub fn signal(&self) -> Option<i32> {
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            self.status.signal()
        }
        #[cfg(not(unix))]
        {
            None
        }
    }
}

/// The number of a POSIX signal by name, or `None` on a host without POSIX
/// signals.
pub fn signal_number(name: &str) -> Option<i32> {
    #[cfg(unix)]
    {
        Some(match name {
            "SIGABRT" => libc::SIGABRT,
            "SIGBUS" => libc::SIGBUS,
            "SIGFPE" => libc::SIGFPE,
            "SIGILL" => libc::SIGILL,
            "SIGKILL" => libc::SIGKILL,
            "SIGPIPE" => libc::SIGPIPE,
            "SIGSEGV" => libc::SIGSEGV,
            "SIGTERM" => libc::SIGTERM,
            "SIGTRAP" => libc::SIGTRAP,
            _ => return None,
        })
    }
    #[cfg(not(unix))]
    {
        let _ = name;
        None
    }
}

/// Runs `command` with `stdin` piped in, killing it after `timeout`.
///
/// `command`'s stdin, stdout and stderr are redirected; anything else (the
/// working directory, the environment, program arguments) is left to the
/// caller.
pub fn run_with_timeout(command: &mut Command, stdin: &[u8], timeout: Duration) -> io::Result<ProcessResult> {
    // A separate process group is what makes the deadline cover everything the
    // child started, not only the child itself.
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        command.process_group(0);
        // SAFETY: between `fork` and `exec` it only makes two system calls.
        unsafe { command.pre_exec(without_core_dump) };
    }

    let mut child = command.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn()?;
    let group = Group::of(&child);
    let mut pipe = child.stdin.take().expect("stdin was just piped");
    let input = stdin.to_vec();
    let writer = std::thread::spawn(move || {
        // A program may exit without reading all of its input: the write
        // failing then is not an error.
        let _ = pipe.write_all(&input);
    });
    let mut stdout = child.stdout.take().expect("stdout was just piped");
    let mut stderr = child.stderr.take().expect("stderr was just piped");
    let stdout_reader = std::thread::spawn(move || read_all(&mut stdout));
    let stderr_reader = std::thread::spawn(move || read_all(&mut stderr));

    let deadline = Instant::now() + timeout;
    let (status, timed_out) = loop {
        match child.try_wait()? {
            Some(status) => break (status, false),
            None if Instant::now() >= deadline => {
                group.kill();
                let _ = child.kill();
                break (child.wait()?, true);
            }
            None => std::thread::sleep(Duration::from_millis(10)),
        }
    };
    // The writers finish when the pipes close; a child tree that ignored the
    // kill is the only way these joins can wait, and the group kill above
    // already covered that tree.
    let _ = writer.join();
    let stdout = stdout_reader.join().unwrap_or_default();
    let stderr = stderr_reader.join().unwrap_or_default();
    Ok(ProcessResult { stdout, stderr, status, timed_out })
}

/// A program that aborts would only end once the system has its core dump. When
/// that goes to a program, Linux doesn't apply the limit of its size, except
/// for 1, which means none.
#[cfg(unix)]
fn without_core_dump() -> io::Result<()> {
    // SAFETY: both calls get a valid `rlimit`. If they fail, the dump is made.
    unsafe {
        let mut limit: libc::rlimit = std::mem::zeroed();
        if libc::getrlimit(libc::RLIMIT_CORE, &raw mut limit) == 0 {
            limit.rlim_cur = limit.rlim_max.min(1);
            libc::setrlimit(libc::RLIMIT_CORE, &raw const limit);
        }
    }
    Ok(())
}

fn read_all(reader: &mut impl Read) -> Vec<u8> {
    let mut bytes = Vec::new();
    let _ = reader.read_to_end(&mut bytes);
    bytes
}

/// The child and everything it started, to be killed together.
#[cfg(unix)]
struct Group(u32);

#[cfg(unix)]
impl Group {
    fn of(child: &Child) -> Self {
        Self(child.id())
    }

    fn kill(&self) {
        // A negative pid names the process group `process_group(0)` created.
        // SAFETY: the pid is of the child this process just spawned, a negative
        // pid addresses its process group, and SIGKILL cannot be blocked.
        unsafe {
            libc::kill(-(self.0 as i32), libc::SIGKILL);
        }
    }
}

/// The child and everything it started, to be killed together. What a process
/// of a job starts belongs to the job, even after its parent has ended.
#[cfg(windows)]
struct Group {
    pid: u32,
    job: Option<OwnedHandle>,
}

#[cfg(windows)]
impl Group {
    fn of(child: &Child) -> Self {
        // SAFETY: both arguments may be null: the job has no name and the
        // default security.
        let job = unsafe { CreateJobObjectW(std::ptr::null(), std::ptr::null()) };
        let job = (!job.is_null()).then(|| {
            // SAFETY: the call above created `job`, and nothing else owns it.
            unsafe { OwnedHandle::from_raw_handle(job) }
        });
        if let Some(job) = &job {
            // A child that has already ended can't join, and needs no kill.
            // SAFETY: both handles are open during the call.
            unsafe { AssignProcessToJobObject(job.as_raw_handle(), child.as_raw_handle()) };
        }
        Self { pid: child.id(), job }
    }

    fn kill(&self) {
        // Reaches what the child started before it joined the job.
        let _ = Command::new("taskkill")
            .args(["/T", "/F", "/PID", &self.pid.to_string()])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
        if let Some(job) = &self.job {
            // SAFETY: the handle is open during the call.
            unsafe { TerminateJobObject(job.as_raw_handle(), 1) };
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(unix)]
    #[test]
    fn a_quick_program_returns_its_output_and_status() {
        let mut command = shell("printf hello; printf world >&2; exit 3");
        let result = run_with_timeout(&mut command, b"", Duration::from_secs(10)).unwrap();
        assert_eq!(result.stdout, b"hello");
        assert_eq!(result.stderr, b"world");
        assert_eq!(result.code(), Some(3));
        assert!(!result.timed_out);
    }

    #[cfg(windows)]
    #[test]
    fn a_quick_program_returns_its_output_and_status() {
        let mut command = Command::new("cmd");
        command.args(["/C", "echo hello& exit /b 3"]);
        let result = run_with_timeout(&mut command, b"", Duration::from_secs(10)).unwrap();
        assert_eq!(result.stdout, b"hello\r\n");
        assert_eq!(result.code(), Some(3));
        assert!(!result.timed_out);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn a_program_starts_without_a_core_dump() {
        let mut command = shell("grep 'Max core file size' /proc/self/limits");
        let result = run_with_timeout(&mut command, b"", Duration::from_secs(10)).unwrap();
        let line = String::from_utf8(result.stdout).unwrap();
        let limits: Vec<_> = line.split_whitespace().skip(4).take(2).collect();
        assert!(matches!(limits[..], ["1", _] | ["0", "0"]), "{line}");
    }

    #[cfg(unix)]
    #[test]
    fn output_larger_than_a_pipe_does_not_block() {
        let mut command = shell("head -c 1048576 /dev/zero | tr '\\0' x; exit 0");
        let result = run_with_timeout(&mut command, b"", Duration::from_secs(10)).unwrap();
        assert_eq!(result.stdout.len(), 1_048_576);
        assert_eq!(result.code(), Some(0));
    }

    #[cfg(unix)]
    #[test]
    fn stderr_larger_than_a_pipe_does_not_block() {
        let mut command = shell("head -c 1048576 /dev/zero | tr '\\0' x >&2; exit 0");
        let result = run_with_timeout(&mut command, b"", Duration::from_secs(10)).unwrap();
        assert_eq!(result.stderr.len(), 1_048_576);
        assert_eq!(result.code(), Some(0));
    }

    #[cfg(unix)]
    #[test]
    fn a_hanging_program_is_killed_at_the_deadline() {
        let mut command = shell("sleep 30");
        let started = Instant::now();
        let result = run_with_timeout(&mut command, b"", Duration::from_secs(1)).unwrap();
        assert!(result.timed_out, "the deadline must end the program");
        assert!(started.elapsed() < Duration::from_secs(5), "the deadline must be enforced promptly");
    }

    #[cfg(windows)]
    #[test]
    fn a_hanging_program_is_killed_at_the_deadline() {
        let mut command = Command::new("cmd");
        command.args(["/C", "ping -n 30 127.0.0.1 >nul"]);
        let started = Instant::now();
        let result = run_with_timeout(&mut command, b"", Duration::from_secs(1)).unwrap();
        assert!(result.timed_out, "the deadline must end the program");
        assert!(started.elapsed() < Duration::from_secs(5), "the deadline must be enforced promptly");
    }

    #[cfg(unix)]
    #[test]
    fn stdin_is_delivered() {
        let mut command = shell("cat");
        let result = run_with_timeout(&mut command, b"line\n", Duration::from_secs(10)).unwrap();
        assert_eq!(result.stdout, b"line\n");
    }

    #[cfg(unix)]
    #[test]
    fn a_signal_ends_the_program() {
        let mut command = shell("kill -ABRT $$");
        let result = run_with_timeout(&mut command, b"", Duration::from_secs(10)).unwrap();
        assert_eq!(result.signal(), Some(libc::SIGABRT));
        assert_eq!(result.code(), None);
        assert_eq!(signal_number("SIGABRT"), Some(libc::SIGABRT));
        assert_eq!(signal_number("SIGNOPE"), None);
    }

    #[cfg(unix)]
    #[test]
    fn the_deadline_kills_a_child_the_program_started() {
        use std::time::Instant;

        // `sleep` inherits the shell's stdout and stderr, and `run_with_timeout`
        // joins its reader threads: those cannot reach EOF while a descendant
        // holds the pipes. A prompt return therefore proves the group kill
        // reached the grandchild. Polling the pid afterwards only observes pid
        // reuse, which made this case flaky on a busy runner.
        let started = Instant::now();
        let mut command = shell("sleep 30 & wait");
        let result = run_with_timeout(&mut command, b"", Duration::from_secs(1)).unwrap();
        assert!(result.timed_out, "the deadline must end the program");
        assert!(
            started.elapsed() < Duration::from_secs(5),
            "a grandchild kept the program's output pipe open past the deadline"
        );
    }

    #[cfg(windows)]
    #[test]
    fn the_deadline_kills_a_process_whose_parent_has_ended() {
        use std::os::windows::process::CommandExt;

        // The inner `cmd` ends at once, so no walk of parent ids finds its
        // `ping`, which holds the program's output pipe for 30 seconds.
        let mut command = Command::new("cmd");
        command.raw_arg("/C start /b cmd /C start /b ping -n 30 127.0.0.1 & ping -n 30 127.0.0.1 >nul");
        let started = Instant::now();
        let result = run_with_timeout(&mut command, b"", Duration::from_secs(1)).unwrap();
        assert!(result.timed_out, "the deadline must end the program");
        assert!(
            started.elapsed() < Duration::from_secs(10),
            "a process without a parent kept the program's output pipe open past the deadline"
        );
    }

    /// A `sh` command; the Windows tests above use `cmd` directly.
    #[cfg(unix)]
    fn shell(script: &str) -> Command {
        let mut command = Command::new("sh");
        command.args(["-c", script]);
        command
    }
}
