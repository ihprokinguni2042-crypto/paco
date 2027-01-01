//! State that belongs to the running task rather than to its worker. The
//! scheduler swaps a task's [`Locals`] in for every resume and back out when
//! the task suspends, so a task parked mid-gradient or while unwinding a
//! panic takes them along and finds them again on whichever worker resumes it. A blocking-pool job gets its own too; the main thread
//! uses the thread's.

use std::cell::RefCell;
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};

use crate::join::TaskPanic;
use crate::scope::Scope;
use crate::stack::StackFrame;

/// Frees a value [`start_recording`] was given.
pub type Release = unsafe fn(*mut ());

/// How many tasks (and threads) are unwinding a panic. Compiled code reads it
/// after every call and asks [`unwinding`] only when it isn't zero.
#[unsafe(no_mangle)]
pub static paco_rt_unwinding_count: AtomicU32 = AtomicU32::new(0);

/// How many tapes record on any task or thread. [`innermost_recording`] runs on
/// every free, and most programs never record.
static RECORDING_COUNT: AtomicUsize = AtomicUsize::new(0);

pub(crate) struct Locals {
    /// The task's stack, null on a thread that runs no task.
    pub(crate) stack: *const StackFrame,
    /// The autodiff tapes recording, innermost last.
    recording: Vec<(*mut (), Release)>,
    /// The panic the task is unwinding, or its cancellation.
    unwinding: Option<TaskPanic>,
    /// How many frames are running the drops they owe on the way out.
    cleaning: u32,
    /// The scope the task or job belongs to; none for a thread that runs neither.
    owner: Option<Arc<Scope>>,
    is_job: bool,
    /// The scopes open on the task, innermost last.
    pub(crate) scopes: Vec<Arc<Scope>>,
    /// The scope the next task goes into, when it isn't the current one.
    pub(crate) selected: Option<Arc<Scope>>,
    /// The stack size of the next task, when it isn't the process's.
    pub(crate) next_stack: Option<usize>,
}

impl Locals {
    pub(crate) const fn new() -> Self {
        Self {
            stack: std::ptr::null(),
            recording: Vec::new(),
            unwinding: None,
            cleaning: 0,
            owner: None,
            is_job: false,
            scopes: Vec::new(),
            selected: None,
            next_stack: None,
        }
    }

    pub(crate) fn of_task(owner: Arc<Scope>) -> Self {
        let mut locals = Self::new();
        locals.owner = Some(owner);
        locals
    }

    pub(crate) fn of_job(owner: Option<Arc<Scope>>) -> Self {
        let mut locals = Self::new();
        locals.owner = owner;
        locals.is_job = true;
        locals
    }

    pub(crate) fn owner(&self) -> Option<&Arc<Scope>> {
        self.owner.as_ref()
    }

    /// The scope whose cancellation ends the running task's waits: none in a job,
    /// or in the drops of a task that is unwinding.
    pub(crate) fn cancellable(&self) -> Option<&Arc<Scope>> {
        self.owner.as_ref().filter(|_| !self.is_job && self.unwinding.is_none())
    }
}

impl Drop for Locals {
    /// Only a task or job that unwound out of a gradient still records here.
    fn drop(&mut self) {
        RECORDING_COUNT.fetch_sub(self.recording.len(), Ordering::Relaxed);
        for (tape, release) in self.recording.drain(..).rev() {
            // SAFETY: `start_recording`'s caller promised that `release(tape)`
            // is sound once for an entry still here when its locals end.
            unsafe { release(tape) };
        }
    }
}

thread_local! {
    static LOCALS: RefCell<Locals> = const { RefCell::new(Locals::new()) };
}

/// Runs `f` on the running task's locals (the thread's outside a task). Out
/// of line, so a caller that suspends never reuses another worker's address.
#[inline(never)]
pub(crate) fn with<R>(f: impl FnOnce(&mut Locals) -> R) -> R {
    LOCALS.with(|locals| f(&mut locals.borrow_mut()))
}

/// Runs `resume` with `locals` in place of this thread's.
pub(crate) fn run_with<R>(locals: &mut Locals, resume: impl FnOnce() -> R) -> R {
    with(|current| std::mem::swap(current, locals));
    let result = resume();
    with(|current| std::mem::swap(current, locals));
    result
}

/// This thread's locals, for the overflow handler: it may interrupt code that
/// has them borrowed, so it reads the stack through the pointer.
pub(crate) fn address() -> *const Locals {
    LOCALS.with(|locals| locals.as_ptr().cast_const())
}

/// Makes `tape` the running task's (or thread's) innermost recording tape.
///
/// # Safety
/// `release(tape)` must be sound to call once if the entry is still there
/// when the task's locals end, so whoever frees `tape` or hands it to another
/// owner must [`stop_recording`] it first, on the same task.
pub unsafe fn start_recording(tape: *mut (), release: Release) {
    RECORDING_COUNT.fetch_add(1, Ordering::Relaxed);
    with(|locals| locals.recording.push((tape, release)));
}

pub fn stop_recording(tape: *mut ()) {
    with(|locals| {
        if let Some(index) = locals.recording.iter().rposition(|&(recording, _)| recording == tape) {
            locals.recording.remove(index);
            RECORDING_COUNT.fetch_sub(1, Ordering::Relaxed);
        }
    });
}

/// The running task's innermost recording tape.
#[inline]
pub fn innermost_recording() -> Option<*mut ()> {
    // A task sees its own count wherever it resumes: the scheduler's handoff
    // orders it.
    if RECORDING_COUNT.load(Ordering::Relaxed) == 0 {
        return None;
    }
    with(|locals| locals.recording.last().map(|&(tape, _)| tape))
}

/// Releases every tape the running task (the thread outside a task) still
/// records, as its locals would when they end.
pub(crate) fn release_recording() {
    let mut ended = Locals::new();
    with(|locals| std::mem::swap(&mut ended.recording, &mut locals.recording));
    // Dropped outside `with`: a release may record or stop recording.
    drop(ended);
}

/// Starts unwinding a panic with `message` out of the running task (the
/// thread outside a task): every compiled frame runs the drops it owes and
/// returns, up to the task's entry, which reports the panic. Returns `false`,
/// starting nothing, when the task is already unwinding one: the new panic came
/// from a drop run on the way out.
pub fn start_unwinding(message: String) -> bool {
    unwind(TaskPanic { message, cancelled: false })
}

/// [`start_unwinding`], for a task whose scope was cancelled.
pub(crate) fn cancel_current() {
    unwind(TaskPanic::cancelled());
}

fn unwind(panic: TaskPanic) -> bool {
    with(|locals| {
        if locals.unwinding.is_some() {
            return false;
        }
        locals.unwinding = Some(panic);
        paco_rt_unwinding_count.fetch_add(1, Ordering::Relaxed);
        true
    })
}

/// Whether the running task is unwinding a panic and isn't inside the drops of
/// a frame it is leaving, which run as ordinary code.
pub fn unwinding() -> bool {
    with(|locals| locals.unwinding.is_some() && locals.cleaning == 0)
}

/// Brackets the drops a frame runs on its way out of an unwinding panic.
pub fn enter_cleanup() {
    with(|locals| locals.cleaning += 1);
}

pub fn leave_cleanup() {
    with(|locals| locals.cleaning -= 1);
}

/// Ends the running task's unwinding, returning its panic.
pub fn take_unwinding() -> Option<TaskPanic> {
    with(|locals| {
        let panic = locals.unwinding.take();
        if panic.is_some() {
            paco_rt_unwinding_count.fetch_sub(1, Ordering::Relaxed);
        }
        panic
    })
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicUsize, Ordering};

    static RELEASED: AtomicUsize = AtomicUsize::new(0);

    /// # Safety
    /// Any pointer will do: it is only counted.
    unsafe fn count(_: *mut ()) {
        RELEASED.fetch_add(1, Ordering::SeqCst);
    }

    /// What compiled code leaves behind when it panics mid-gradient: a tape
    /// still recording, and the panic unwinding.
    fn record_and_panic() {
        // SAFETY: `count` is sound to call with any pointer, any number of times.
        unsafe { super::start_recording(std::ptr::null_mut(), count) };
        assert!(super::start_unwinding("mid-gradient".to_string()));
    }

    #[test]
    fn a_task_or_blocking_job_that_panics_mid_gradient_releases_its_tapes() {
        let runtime = crate::Runtime::new(1);
        let task = crate::spawn(&runtime, record_and_panic);
        let job = runtime.spawn_blocking(record_and_panic);
        assert_eq!(task.join().expect_err("the task panics").message, "mid-gradient");
        assert_eq!(job.join().expect_err("the job panics").message, "mid-gradient");
        assert_eq!(RELEASED.load(Ordering::SeqCst), 2);
        assert_eq!(super::innermost_recording(), None, "the test thread records nothing");
        assert!(!super::unwinding(), "the test thread unwinds nothing");
    }

    #[test]
    fn a_panic_during_cleanup_does_not_start_another() {
        let runtime = crate::Runtime::new(1);
        let task = crate::spawn(&runtime, || {
            let first = super::start_unwinding("first".to_string());
            super::enter_cleanup();
            let while_cleaning = super::unwinding();
            let second = super::start_unwinding("second".to_string());
            super::leave_cleanup();
            (first, while_cleaning, second, super::unwinding(), super::take_unwinding().expect("it unwinds").message)
        });
        let observed = task.join().expect("the task ends its own unwinding");
        assert_eq!(observed, (true, false, false, true, "first".to_string()));
    }
}
