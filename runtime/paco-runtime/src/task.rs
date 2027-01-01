use std::cell::Cell;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use corosensei::{Coroutine, CoroutineResult, Yielder};

use crate::join::Finish;
use crate::locals::Locals;
use crate::scheduler::SchedulerShared;
use crate::scope::{Cancelled, Scope};
use crate::stack::{Stack, StackFrame, new_stack, recycle_stack};

// Thread-local accessors stay out of line: a task can resume on another
// worker, and an inlined access could reuse the previous thread's slot.
#[inline(never)]
pub(crate) fn suspend_current() {
    let ptr = CURRENT_YIELDER.with(Cell::get);
    assert!(!ptr.is_null(), "suspend called outside a running task");
    // SAFETY: a non-null `CURRENT_YIELDER` is the `Yielder` of the task this
    // thread is resuming right now: the task's body stores it on its first
    // run, and `resume` restores it before every later run and clears it
    // after each. The `Yielder` lives in the coroutine's initial frame until
    // the coroutine returns.
    let yielder = unsafe { &*(ptr as *const Yielder<(), ()>) };
    yielder.suspend(());
}

/// Suspends the running task until `waker` wakes it, or until the task is
/// cancelled, which one that is unwinding already isn't.
pub(crate) fn suspend_cancellable(waker: &Waker) -> Result<(), Cancelled> {
    let Some(scope) = crate::locals::with(|locals| locals.cancellable().cloned()) else {
        suspend_current();
        return Ok(());
    };
    let mut parked = waker.task.parked();
    if scope.is_cancelled() {
        drop(parked);
        // Taking the wakeup leaves nothing to wake, unless it came first and has
        // the task in the scheduler's queue.
        if waker.fired.swap(true, Ordering::AcqRel) {
            suspend_current();
        }
        return Err(Cancelled);
    }
    *parked = Some(waker.fired.clone());
    drop(parked);
    suspend_current();
    *waker.task.parked() = None;
    if scope.is_cancelled() { Err(Cancelled) } else { Ok(()) }
}

#[inline(never)]
pub(crate) fn current_waker() -> Option<Waker> {
    CURRENT_WAKER.with(|cell| cell.borrow().clone())
}

pub fn yield_now() {
    if let Some(waker) = current_waker() {
        waker.wake();
    }
    suspend_current();
}

thread_local! {
    static CURRENT_YIELDER: Cell<*const ()> = const { Cell::new(std::ptr::null()) };
    static CURRENT_WAKER: std::cell::RefCell<Option<Waker>> = const { std::cell::RefCell::new(None) };
}

pub(crate) type TaskCoroutine = Coroutine<(), (), (), Stack>;

struct Unfinished {
    coroutine: TaskCoroutine,
    /// The task's locals while it is parked.
    locals: Locals,
    completion: Arc<dyn Finish>,
}

pub(crate) struct TaskEntry {
    /// None once the task has finished.
    coroutine: std::sync::Mutex<Option<Unfinished>>,
    yielder: Arc<AtomicUsize>,
    stack: StackFrame,
    /// The wakeup the task waits for, while cancelling it may end the wait.
    parked: std::sync::Mutex<Option<Arc<AtomicBool>>>,
}

impl TaskEntry {
    fn parked(&self) -> std::sync::MutexGuard<'_, Option<Arc<AtomicBool>>> {
        self.parked.lock().expect("the parked lock is never held across a panic")
    }

    /// Ends the wait of a task whose scope has just been cancelled. One that is
    /// running sees the cancellation when it next waits.
    pub(crate) fn wake_cancelled(self: &Arc<Self>, scheduler: &Arc<SchedulerShared>) {
        if let Some(fired) = self.parked().take() {
            Waker { task: self.clone(), scheduler: scheduler.clone(), fired }.wake();
        }
    }
}

// SAFETY: the coroutine is the only field that isn't `Send`. Its stack holds what the task owns. An `Rc`, a `Cell` or a
// `RefCell` on it is used by no other task (`PACO-E0505`), and the `coroutine`
// mutex orders the workers that run this one, so its plain count and state are
// never raced on. The scheduler's thread-locals are reset around every
// resumption, and the task's `Locals` swapped in and out with it, all read
// through `#[inline(never)]` accessors, so no thread-local address is cached on
// the stack when the task resumes on another worker. The `Locals` hold only
// addresses of heap slots and autodiff tapes, which any thread may use, the
// functions that release the tapes, and the message of a panic unwinding.
unsafe impl Send for TaskEntry {}
// SAFETY: a shared `TaskEntry` reaches its coroutine only through the
// `coroutine` mutex, so at most one worker resumes it at a time.
unsafe impl Sync for TaskEntry {}

pub(crate) type TaskRef = Arc<TaskEntry>;

#[derive(Clone)]
pub(crate) struct Waker {
    task: TaskRef,
    scheduler: Arc<SchedulerShared>,
    fired: Arc<AtomicBool>,
}

impl Waker {
    pub(crate) fn wake(&self) {
        if !self.fired.swap(true, Ordering::AcqRel) {
            self.scheduler.enqueue(self.task.clone());
        }
    }

    /// Whether `wake` has put the task back in the scheduler's queue.
    pub(crate) fn fired(&self) -> bool {
        self.fired.load(Ordering::Acquire)
    }

    pub(crate) fn same(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.fired, &other.fired)
    }
}

#[inline(never)]
pub(crate) fn new_waker_for_current(scheduler: &Arc<SchedulerShared>) -> Option<Waker> {
    CURRENT_TASK.with(|cell| {
        cell.borrow().clone().map(|task| Waker {
            task,
            scheduler: scheduler.clone(),
            fired: Arc::new(AtomicBool::new(false)),
        })
    })
}

thread_local! {
    static CURRENT_TASK: std::cell::RefCell<Option<TaskRef>> = const { std::cell::RefCell::new(None) };
}

pub(crate) fn spawn_task<F>(body: F, completion: Arc<dyn Finish>, owner: Arc<Scope>) -> TaskRef
where
    F: FnOnce() + Send + 'static,
{
    let yielder = Arc::new(AtomicUsize::new(0));
    let slot = yielder.clone();
    let stack = new_stack();
    let frame = StackFrame::new(&stack);
    let coroutine = TaskCoroutine::with_stack(stack, move |yielder: &Yielder<(), ()>, ()| {
        let ptr = yielder as *const Yielder<(), ()> as *const ();
        slot.store(ptr as usize, Ordering::Release);
        CURRENT_YIELDER.with(|cell| cell.set(ptr));
        body();
    });
    Arc::new(TaskEntry {
        coroutine: std::sync::Mutex::new(Some(Unfinished { coroutine, locals: Locals::of_task(owner), completion })),
        yielder,
        stack: frame,
        parked: std::sync::Mutex::new(None),
    })
}

pub(crate) fn resume(task: &TaskRef, scheduler: &Arc<SchedulerShared>) -> TaskPoll {
    CURRENT_TASK.with(|cell| *cell.borrow_mut() = Some(task.clone()));
    let waker = new_waker_for_current(scheduler);
    CURRENT_WAKER.with(|cell| *cell.borrow_mut() = waker);

    let mut guard = task.coroutine.lock().expect("task lock is never held across a panic: the task's own is caught");
    let Unfinished { coroutine, locals, .. } = guard.as_mut().expect("resumed a finished task");
    locals.stack = &task.stack;
    CURRENT_YIELDER.with(|cell| cell.set(task.yielder.load(Ordering::Acquire) as *const ()));
    let outcome = crate::locals::run_with(locals, || catch_unwind(AssertUnwindSafe(|| coroutine.resume(()))));

    CURRENT_TASK.with(|cell| *cell.borrow_mut() = None);
    CURRENT_WAKER.with(|cell| *cell.borrow_mut() = None);
    CURRENT_YIELDER.with(|cell| cell.set(std::ptr::null()));

    match outcome {
        Ok(CoroutineResult::Yield(())) => TaskPoll::Suspended,
        Ok(CoroutineResult::Return(())) | Err(_) => {
            let finished = guard.take();
            drop(guard);
            if let Some(Unfinished { coroutine, completion, .. }) = finished {
                recycle_stack(coroutine.into_stack());
                completion.finish();
            }
            TaskPoll::Finished
        }
    }
}

pub(crate) enum TaskPoll {
    Suspended,
    Finished,
}

#[cfg(test)]
mod tests {
    use std::sync::Weak;

    use super::*;

    struct ReleasedBefore {
        held: Weak<()>,
        released: AtomicBool,
    }

    impl Finish for ReleasedBefore {
        fn finish(&self) {
            self.released.store(self.held.upgrade().is_none(), Ordering::Release);
        }
    }

    #[test]
    fn a_task_finishes_after_its_stack_let_go_of_everything() {
        let runtime = crate::scheduler::Runtime::new(1);
        let held = Arc::new(());
        let completion = Arc::new(ReleasedBefore { held: Arc::downgrade(&held), released: AtomicBool::new(false) });
        runtime.spawn_raw(
            move || {
                let _held = held;
                yield_now();
            },
            completion.clone(),
            runtime.root_scope().clone(),
            |_| {},
        );
        runtime.run_until_idle();
        assert!(completion.released.load(Ordering::Acquire));
    }
}
