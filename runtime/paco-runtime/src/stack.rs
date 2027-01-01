//! The stacks tasks run on. Each has the size
//! `PACO_TASK_STACK` sets, unless the program chose one for its task, followed
//! by a guard page, and never grows or moves: compiled code holds borrows into
//! it.

use std::ffi::OsStr;
use std::sync::{Mutex, OnceLock};

use corosensei::stack::Stack as _;

#[cfg(not(target_os = "linux"))]
pub use corosensei::stack::DefaultStack as Stack;
#[cfg(target_os = "linux")]
pub use linux::Stack;

const DEFAULT_SIZE: usize = 1024 * 1024;
const MIN_SIZE: usize = 64 * 1024;

static SIZE: OnceLock<usize> = OnceLock::new();

#[derive(Debug, PartialEq, Eq)]
pub struct InvalidStackSize;

impl std::fmt::Display for InvalidStackSize {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "expected a number of bytes >= {MIN_SIZE}")
    }
}

impl std::error::Error for InvalidStackSize {}

fn parse_size(value: &OsStr) -> Result<usize, InvalidStackSize> {
    let size = value.to_str().and_then(|text| text.parse::<usize>().ok());
    // No address space holds `isize::MAX` bytes: creating the stack reports it.
    size.filter(|&size| size >= MIN_SIZE)
        .map(|size| size.min(isize::MAX as usize).next_multiple_of(crate::overflow::page_size()))
        .ok_or(InvalidStackSize)
}

/// Sets the size of every stack this process creates, in bytes, rounded up to
/// the page size. Does nothing once a stack exists.
pub fn set_stack_size(value: &OsStr) -> Result<(), InvalidStackSize> {
    let size = parse_size(value)?;
    let _ = SIZE.set(size);
    Ok(())
}

/// Gives the next task that the calling one starts a stack of `bytes`.
pub fn set_next_stack_size(bytes: u64) {
    let size = chosen_size(bytes);
    crate::locals::with(|locals| locals.next_stack = Some(size));
}

fn stack_size() -> usize {
    *SIZE.get_or_init(|| DEFAULT_SIZE.next_multiple_of(crate::overflow::page_size()))
}

/// How much memory the stacks of finished tasks hold at most, while they wait
/// for the next ones.
const MAX_KEPT_BYTES: usize = 16 * 1024 * 1024;

/// How much of a kept stack stays in memory, from the end where tasks start.
#[cfg(target_os = "linux")]
fn kept_bytes() -> usize {
    64 * 1024
}

/// All of it: a stack doesn't give its memory back here.
#[cfg(not(target_os = "linux"))]
fn kept_bytes() -> usize {
    stack_size()
}

/// How many stacks are kept.
fn max_kept() -> usize {
    MAX_KEPT_BYTES / kept_bytes()
}

static KEPT: Kept = Kept(Mutex::new(Vec::new()));

struct Kept(Mutex<Vec<Stack>>);

impl Kept {
    fn stacks(&self) -> std::sync::MutexGuard<'_, Vec<Stack>> {
        self.0.lock().expect("nothing panics with the kept stacks locked")
    }

    fn take(&self) -> Option<Stack> {
        self.stacks().pop()
    }

    /// Keeps `stack`, or gives it back when there are enough.
    fn put(&self, stack: Stack) -> Option<Stack> {
        let mut stacks = self.stacks();
        if stacks.len() >= max_kept() {
            return Some(stack);
        }
        stacks.push(stack);
        None
    }
}

/// The size of a stack that the program asks `bytes` for.
fn chosen_size(bytes: u64) -> usize {
    let size = usize::try_from(bytes).unwrap_or(usize::MAX).clamp(MIN_SIZE, isize::MAX as usize);
    size.next_multiple_of(crate::overflow::page_size())
}

/// Takes the stack of a finished task, for a later one or to free it. Only
/// those of the process's size are kept.
pub fn recycle_stack(stack: Stack, frame: &StackFrame) {
    if frame.size != stack_size() {
        return;
    }
    #[cfg(target_os = "linux")]
    stack.trim(kept_bytes());
    drop(KEPT.put(stack));
}

/// The stack of a finished task or a new one, of `chosen` bytes or of the
/// process's size. Ends the process when the system has no memory or no memory
/// mapping left for one.
pub fn new_stack(chosen: Option<usize>) -> (Stack, StackFrame) {
    let size = chosen.unwrap_or_else(stack_size);
    let kept = if size == stack_size() { KEPT.take() } else { None };
    let stack = kept.unwrap_or_else(|| {
        crate::overflow::reserve_handler_stack();
        Stack::new(size).unwrap_or_else(|error| {
            crate::flush_stdout();
            eprintln!("fatal: could not create a task's stack ({size} bytes): {error}");
            std::process::abort()
        })
    });
    let frame = StackFrame::new(&stack, size, chosen.is_some());
    (stack, frame)
}

/// Linux limits how many mappings a process has (65530 by default), and a
/// guard page of another protection than its stack makes two of each stack.
/// Guards installed with `madvise` (Linux 6.13) let the kernel keep all the
/// stacks in one mapping, so only memory limits how many there are.
#[cfg(target_os = "linux")]
mod linux {
    use std::io::{Error, Result};

    use corosensei::stack::valgrind::ValgrindStackRegistration;
    use corosensei::stack::{MIN_STACK_SIZE, StackPointer};

    /// Missing from the `libc` crate.
    const MADV_GUARD_INSTALL: libc::c_int = 102;

    pub struct Stack {
        /// The lowest address, where the guard page is.
        limit: *mut libc::c_void,
        len: usize,
        /// Dropped, like every field, once `drop` has run: it only tells
        /// Valgrind that the range is no longer a stack.
        _valgrind: ValgrindStackRegistration,
    }

    // SAFETY: `Stack` owns its mapping, which any thread may use and unmap.
    unsafe impl Send for Stack {}
    // SAFETY: a shared `Stack` only tells its addresses.
    unsafe impl Sync for Stack {}

    impl Stack {
        /// A stack of at least `size` bytes above a guard page.
        pub fn new(size: usize) -> Result<Self> {
            let page = crate::overflow::page_size();
            let len = size
                .max(MIN_STACK_SIZE)
                .checked_next_multiple_of(page)
                .and_then(|size| size.checked_add(page))
                .ok_or(Error::from(std::io::ErrorKind::OutOfMemory))?;
            // SAFETY: an anonymous mapping where the kernel chooses touches no
            // memory in use, and the guard goes in its lowest page. Dropping
            // `stack` unmaps it when the guard fails.
            unsafe {
                let limit = libc::mmap(
                    std::ptr::null_mut(),
                    len,
                    libc::PROT_READ | libc::PROT_WRITE,
                    libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_STACK,
                    -1,
                    0,
                );
                if limit == libc::MAP_FAILED {
                    return Err(Error::last_os_error());
                }
                let stack = Self { limit, len, _valgrind: ValgrindStackRegistration::new(limit.cast(), len) };
                if libc::madvise(limit, page, MADV_GUARD_INSTALL) != 0
                    && libc::mprotect(limit, page, libc::PROT_NONE) != 0
                {
                    return Err(Error::last_os_error());
                }
                Ok(stack)
            }
        }

        /// Gives the memory of the stack back to the system, except the
        /// `keep` bytes at its base. The stack must not be in use.
        pub(super) fn trim(&self, keep: usize) {
            let page = crate::overflow::page_size();
            let Some(len) = self.len.checked_sub(page + keep.next_multiple_of(page)) else { return };
            // SAFETY: the range starts above the guard page and ends inside the
            // mapping, and no task runs on it, so nothing needs what it holds.
            // A failure only leaves the pages where they are.
            unsafe { libc::madvise(self.limit.byte_add(page), len, libc::MADV_DONTNEED) };
        }
    }

    impl Drop for Stack {
        fn drop(&mut self) {
            // SAFETY: the range is the mapping `new` made, and nothing runs on
            // a stack being dropped.
            let result = unsafe { libc::munmap(self.limit, self.len) };
            debug_assert_eq!(result, 0, "{}", Error::last_os_error());
        }
    }

    // SAFETY: the mapping is page-aligned, holds at least `MIN_STACK_SIZE`
    // writable bytes and has a guard page at its low end.
    unsafe impl corosensei::stack::Stack for Stack {
        fn base(&self) -> StackPointer {
            StackPointer::new(self.limit as usize + self.len).expect("a mapping does not end at address 0")
        }

        fn limit(&self) -> StackPointer {
            StackPointer::new(self.limit as usize).expect("the kernel maps nothing at address 0")
        }
    }
}

/// Where a task's stack lies.
#[derive(Clone, Copy)]
pub struct StackFrame {
    /// The lowest address, guard page included.
    pub(crate) limit: usize,
    #[cfg_attr(unix, expect(dead_code, reason = "Unix compares the guard page only"))]
    pub(crate) base: usize,
    pub(crate) size: usize,
    /// Whether the program chose the size, rather than `PACO_TASK_STACK`.
    pub(crate) chosen: bool,
}

impl StackFrame {
    fn new(stack: &Stack, size: usize, chosen: bool) -> Self {
        Self { limit: stack.limit().get(), base: stack.base().get(), size, chosen }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_stack_size_is_a_number_of_bytes_rounded_up_to_the_page() {
        let page = crate::overflow::page_size();
        let parse = |text: &str| parse_size(OsStr::new(text));
        assert_eq!(parse("65536"), Ok(65536));
        assert_eq!(parse("1000001"), Ok(1_000_001_usize.next_multiple_of(page)));
        for invalid in ["", "abc", "-1", "65535", "1MiB", "99999999999999999999999"] {
            assert_eq!(parse(invalid), Err(InvalidStackSize), "{invalid:?}");
        }
        assert!(parse(&usize::MAX.to_string()).is_ok(), "rounding does not overflow");
    }

    #[test]
    fn a_kept_stack_is_the_next_one_and_there_is_a_limit() {
        let kept = Kept(Mutex::new(Vec::new()));
        assert!(kept.take().is_none());
        let max = max_kept();
        assert!((1..=256).contains(&max));
        let stacks: Vec<Stack> = (0..=max).map(|_| new_stack(None).0).collect();
        let limits: Vec<_> = stacks.iter().map(|stack| stack.limit()).collect();
        let rejected: Vec<_> = stacks.into_iter().filter_map(|stack| kept.put(stack)).collect();
        assert_eq!(rejected.iter().map(|stack| stack.limit()).collect::<Vec<_>>(), limits[max..]);
        assert_eq!(kept.take().map(|stack| stack.limit()), Some(limits[max - 1]));
    }

    /// `main` is not a worker: it has no `ThreadGuard`, and it creates stacks.
    #[cfg(windows)]
    #[test]
    fn a_stack_has_room_for_the_overflow_handler_whichever_thread_creates_it() {
        let guaranteed = std::thread::spawn(|| new_stack(None).0.teb_fields().GuaranteedStackBytes).join().unwrap();
        assert!(guaranteed >= crate::overflow::HANDLER_STACK as usize, "{guaranteed} bytes");
    }
}
