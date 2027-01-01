use std::cell::RefCell;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering, fence};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

use crossbeam_deque::{Injector, Steal, Stealer, Worker};

use crate::blocking::BlockingPool;
use crate::io::{IoDriver, Signal, Wake};
use crate::join::{Finish, JoinHandle};
use crate::scope::Scope;
use crate::task::{self, TaskPoll, TaskRef};

/// How often a worker looks at the global queue before its own.
const GLOBAL_EVERY: u32 = 61;

/// How long an idle worker leaves a task to the worker that woke it, which is
/// likely to suspend and run it sooner than another thread can.
const NAP: Duration = Duration::from_micros(50);

pub(crate) struct SchedulerShared {
    injector: Injector<TaskRef>,
    stealers: Vec<Stealer<TaskRef>>,
    /// Whether a task went into a worker's own queue since an idle worker last
    /// looked at all of them. That worker naps first and then steals it.
    unattended: AtomicBool,
    /// How many workers are parked, or about to be, and not woken yet. Only
    /// changes with the lock of `wakeups` held.
    parked: AtomicUsize,
    /// How many wakeups no worker has taken yet.
    wakeups: (Mutex<usize>, Condvar),
    shutdown: AtomicBool,
    active: AtomicUsize,
    done: (Mutex<bool>, Condvar),
}

impl SchedulerShared {
    pub(crate) fn enqueue(&self, task: TaskRef) {
        self.injector.push(task);
        self.notify_parked();
    }

    /// Queues a task that the caller woke. On a worker with nothing else to
    /// run it goes next, without another thread: the caller often waits for it.
    pub(crate) fn enqueue_woken(&self, task: TaskRef) {
        if let Some(task) = push_local(self, task) {
            return self.enqueue(task);
        }
        self.watch_local_queues();
    }

    /// For a task in a worker's own queue, when that worker may compute for a
    /// long time: one idle worker looks after it. With none idle, the next one
    /// to be sees the flag.
    fn watch_local_queues(&self) {
        fence(Ordering::SeqCst);
        if !self.unattended.load(Ordering::SeqCst) && !self.unattended.swap(true, Ordering::SeqCst) {
            self.notify_parked();
        }
    }

    /// Wakes a parked worker, if there is one, for a task queued before.
    fn notify_parked(&self) {
        // Either this sees the worker that is about to park, or that worker,
        // which counts itself first, sees the task.
        fence(Ordering::SeqCst);
        if self.parked.load(Ordering::SeqCst) == 0 {
            return;
        }
        let (lock, cv) = &self.wakeups;
        let mut wakeups = lock.lock().expect("park lock is never held across a panic");
        if self.parked.load(Ordering::SeqCst) > 0 {
            // Here and not when it runs again, or each task until then would
            // wake the same worker.
            self.parked.fetch_sub(1, Ordering::SeqCst);
            *wakeups += 1;
            cv.notify_one();
        }
    }

    fn task_finished(&self) {
        if self.active.fetch_sub(1, Ordering::AcqRel) == 1 {
            let (lock, cv) = &self.done;
            *lock.lock().expect("idle lock is never held across a panic") = true;
            cv.notify_all();
        }
    }
}

pub struct Runtime {
    shared: Arc<SchedulerShared>,
    workers: Vec<std::thread::JoinHandle<()>>,
    blocking: BlockingPool,
    io: Arc<IoDriver>,
    root: Arc<Scope>,
}

impl Runtime {
    pub fn new(worker_count: usize) -> Self {
        let worker_count = worker_count.max(1);
        let workers: Vec<Worker<TaskRef>> = (0..worker_count).map(|_| Worker::new_fifo()).collect();
        let stealers = workers.iter().map(Worker::stealer).collect();
        let shared = Arc::new(SchedulerShared {
            injector: Injector::new(),
            stealers,
            unattended: AtomicBool::new(false),
            parked: AtomicUsize::new(0),
            wakeups: (Mutex::new(0), Condvar::new()),
            shutdown: AtomicBool::new(false),
            active: AtomicUsize::new(0),
            done: (Mutex::new(false), Condvar::new()),
        });

        let handles = workers
            .into_iter()
            .map(|local| {
                let shared = shared.clone();
                std::thread::spawn(move || worker_loop(local, shared))
            })
            .collect();

        let io = IoDriver::start();
        let root = Scope::new(shared.clone(), io.clone(), None);
        Self { shared, workers: handles, blocking: BlockingPool::new(), io, root }
    }

    /// The scope of the tasks started outside every other one.
    pub fn root_scope(&self) -> &Arc<Scope> {
        &self.root
    }

    /// Opens a scope on the calling task, inside its current one. The same task
    /// has to [`close`](Scope::close) it, after those it opens later.
    pub fn open_scope(&self) -> Arc<Scope> {
        let scope = Scope::new(self.shared.clone(), self.io.clone(), Some(self.current_scope()));
        crate::locals::with(|locals| locals.scopes.push(scope.clone()));
        scope
    }

    /// The scope a task started by the caller belongs to.
    pub(crate) fn current_scope(&self) -> Arc<Scope> {
        crate::locals::with(|locals| locals.scopes.last().or(locals.owner()).cloned())
            .unwrap_or_else(|| self.root.clone())
    }

    /// The most jobs that run at once; more wait in a queue.
    pub fn limit_blocking(&mut self, threads: std::num::NonZeroUsize) {
        self.blocking = BlockingPool::with_threads(threads);
    }

    /// Runs `f` on the blocking pool, in the caller's current scope.
    pub fn spawn_blocking<T, F>(&self, f: F) -> JoinHandle<T>
    where
        T: Send + 'static,
        F: FnOnce() -> T + Send + 'static,
    {
        self.blocking.spawn(self, &self.current_scope(), f)
    }

    /// Runs `f` on the blocking pool for the runtime's own purposes: no scope
    /// waits for it or cancels it.
    pub fn run_blocking<T, F>(&self, f: F) -> JoinHandle<T>
    where
        T: Send + 'static,
        F: FnOnce() -> T + Send + 'static,
    {
        self.blocking.run(self, f)
    }

    pub fn wait_readable(&self, source: &impl crate::io::Source) -> std::io::Result<()> {
        self.io.wait_readable(source, None, None, &self.shared).map(|_| ())
    }

    /// Suspends the caller until `source` can be read, `deadline` passes or
    /// `stop` fires, whichever comes first.
    pub fn wait_readable_until(
        &self,
        source: &impl crate::io::Source,
        deadline: Option<Instant>,
        stop: Option<&Signal>,
    ) -> std::io::Result<Wake> {
        self.io.wait_readable(source, deadline, stop, &self.shared)
    }

    pub fn wait_writable(&self, source: &impl crate::io::Source) -> std::io::Result<()> {
        self.io.wait_writable(source, None, None, &self.shared).map(|_| ())
    }

    /// As `wait_readable_until`, for writing.
    pub fn wait_writable_until(
        &self,
        source: &impl crate::io::Source,
        deadline: Option<Instant>,
        stop: Option<&Signal>,
    ) -> std::io::Result<Wake> {
        self.io.wait_writable(source, deadline, stop, &self.shared)
    }

    /// Suspends the caller until `signal` fires, or until `deadline` passes.
    pub fn wait_signal(&self, signal: &Signal, deadline: Option<Instant>) -> Wake {
        self.io.wait_signal(signal, deadline, &self.shared)
    }

    /// Suspends the calling task (or, outside the scheduler, the calling
    /// thread) until the descriptor `fd` is ready for `interest`, without
    /// blocking a worker.
    #[cfg(unix)]
    pub fn wait_fd(&self, fd: std::os::fd::BorrowedFd<'_>, interest: crate::io::Interest) -> std::io::Result<()> {
        match interest {
            crate::io::Interest::Readable => self.wait_readable(&fd),
            crate::io::Interest::Writable => self.wait_writable(&fd),
        }
    }

    /// Suspends the calling task (or, outside the scheduler, the calling
    /// thread) until `deadline`, without blocking a worker.
    pub fn sleep_until(&self, deadline: Instant) {
        self.io.sleep_until(deadline, &self.shared)
    }

    pub(crate) fn io(&self) -> &crate::io::IoDriver {
        &self.io
    }

    pub(crate) fn shared(&self) -> &Arc<SchedulerShared> {
        &self.shared
    }

    /// `created` runs on the new task before any worker can.
    pub(crate) fn spawn_raw<F>(
        &self,
        body: F,
        completion: Arc<dyn Finish>,
        owner: Arc<Scope>,
        created: impl FnOnce(&TaskRef),
    ) where
        F: FnOnce() + Send + 'static,
    {
        self.shared.active.fetch_add(1, Ordering::AcqRel);
        let task = task::spawn_task(body, completion, owner);
        created(&task);
        self.shared.enqueue(task);
    }

    /// Blocks the calling (non-task) thread until every spawned task has
    /// finished.
    pub fn run_until_idle(&self) {
        let (lock, cv) = &self.shared.done;
        let mut done = lock.lock().expect("idle lock is never held across a panic");
        while self.shared.active.load(Ordering::Acquire) > 0 {
            done = cv.wait(done).expect("idle lock is never held across a panic");
        }
        drop(done);
    }
}

impl Drop for Runtime {
    fn drop(&mut self) {
        self.io.shutdown();
        self.shared.shutdown.store(true, Ordering::Release);
        let (lock, cv) = &self.shared.wakeups;
        *lock.lock().expect("park lock is never held across a panic") += self.workers.len();
        cv.notify_all();
        for handle in self.workers.drain(..) {
            let _ = handle.join();
        }
    }
}

thread_local! {
    /// The queue of the worker this thread is, and the worker's runtime.
    static LOCAL: RefCell<Option<(Worker<TaskRef>, Arc<SchedulerShared>)>> = const { RefCell::new(None) };
}

/// Puts `task` in the calling worker's own queue when nothing waits there, or
/// gives it back. Out of line, as every thread-local a task reaches.
#[inline(never)]
fn push_local(shared: &SchedulerShared, task: TaskRef) -> Option<TaskRef> {
    LOCAL.with_borrow(|local| match local {
        Some((queue, runtime)) if std::ptr::eq(&**runtime, shared) && queue.is_empty() => {
            queue.push(task);
            None
        }
        _ => Some(task),
    })
}

/// Queues the running task behind every other one.
#[inline(never)]
pub(crate) fn requeue(task: TaskRef) {
    LOCAL.with_borrow(|local| {
        let (_, shared) = local.as_ref().expect("a task runs on a worker");
        shared.enqueue(task);
    });
}

fn worker_loop(queue: Worker<TaskRef>, shared: Arc<SchedulerShared>) {
    let _overflow = crate::overflow::ThreadGuard::install();
    LOCAL.set(Some((queue, shared.clone())));
    let mut ran_a_task = false;
    let mut napped = false;
    let mut turn = 0u32;
    while !shared.shutdown.load(Ordering::Acquire) {
        turn = turn.wrapping_add(1);
        let Some(task) = find_task(&shared, turn, napped) else {
            // Once per idle spell, so idle workers never contend for stdout
            // with a task that is busy printing.
            if std::mem::take(&mut ran_a_task) {
                crate::stdout::flush_before_wait();
            }
            napped = park(&shared);
            continue;
        };
        napped = false;
        // Several tasks in the queues of other workers may have woken only this
        // one, and it has one task now, from there or not.
        if !std::mem::replace(&mut ran_a_task, true) && shared.stealers.iter().any(|queue| !queue.is_empty()) {
            shared.watch_local_queues();
        }
        match task::resume(&task) {
            TaskPoll::Suspended => {}
            TaskPoll::Finished => shared.task_finished(),
        }
    }
    // While the thread still has its other locals: a task left in the queue
    // drops what it holds.
    drop(LOCAL.take());
}

fn find_task(shared: &SchedulerShared, turn: u32, napped: bool) -> Option<TaskRef> {
    LOCAL.with_borrow(|local| {
        let (queue, _) = local.as_ref().expect("set when the worker starts");
        let global = || {
            let task = steal(|| shared.injector.steal_batch_and_pop(queue))?;
            if !queue.is_empty() {
                shared.notify_parked();
            }
            Some(task)
        };
        // Two tasks that wake each other never leave the worker's queue empty.
        if turn.is_multiple_of(GLOBAL_EVERY)
            && let Some(task) = global()
        {
            return Some(task);
        }
        queue.pop().or_else(global).or_else(|| {
            let may_steal = napped || !shared.unattended.load(Ordering::SeqCst);
            may_steal.then(|| shared.stealers.iter().find_map(|other| steal(|| other.steal())))?
        })
    })
}

fn steal(mut attempt: impl FnMut() -> Steal<TaskRef>) -> Option<TaskRef> {
    loop {
        match attempt() {
            Steal::Success(task) => return Some(task),
            Steal::Retry => {}
            Steal::Empty => return None,
        }
    }
}

/// Waits until there may be a task to run. Gives `true` after a nap, when a
/// task that another worker still has in its queue has waited long enough.
fn park(shared: &SchedulerShared) -> bool {
    let (lock, cv) = &shared.wakeups;
    let wakeups = lock.lock().expect("park lock is never held across a panic");
    shared.parked.fetch_add(1, Ordering::SeqCst);
    fence(Ordering::SeqCst);
    let nap = shared.unattended.load(Ordering::SeqCst);
    // What was queued before is seen here. Whoever queues after this waits for
    // the lock, and then wakes this worker.
    if shared.shutdown.load(Ordering::SeqCst)
        || !shared.injector.is_empty()
        || !nap && shared.stealers.iter().any(|queue| !queue.is_empty())
    {
        shared.parked.fetch_sub(1, Ordering::SeqCst);
        return false;
    }
    let none = |wakeups: &mut usize| *wakeups == 0;
    let mut wakeups = if nap {
        cv.wait_timeout_while(wakeups, NAP, none).expect("park lock is never held across a panic").0
    } else {
        cv.wait_while(wakeups, none).expect("park lock is never held across a panic")
    };
    if *wakeups > 0 {
        *wakeups -= 1;
    } else {
        shared.parked.fetch_sub(1, Ordering::SeqCst);
    }
    drop(wakeups);
    if nap {
        // Before this worker looks at the queues: a task pushed after that
        // finds the flag clear and sets it again.
        shared.unattended.store(false, Ordering::SeqCst);
        fence(Ordering::SeqCst);
    }
    nap
}
