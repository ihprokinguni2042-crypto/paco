use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};
use std::thread::Thread;

use crate::scheduler::SchedulerShared;
use crate::scope::Cancelled;
use crate::task::{self, Waker};

#[derive(Clone)]
pub(crate) enum Notify {
    Task(Waker),
    /// The flag says that `notify` came: a thread can also wake up for no reason.
    Thread(Thread, Arc<AtomicBool>),
}

impl Notify {
    pub(crate) fn current(scheduler: &Arc<SchedulerShared>) -> Self {
        match task::new_waker_for_current(scheduler) {
            Some(waker) => Notify::Task(waker),
            None => Notify::Thread(std::thread::current(), Arc::new(AtomicBool::new(false))),
        }
    }

    pub(crate) fn notify(&self) {
        match self {
            Notify::Task(waker) => waker.wake(),
            Notify::Thread(thread, notified) => {
                notified.store(true, Ordering::Release);
                thread.unpark();
            }
        }
    }

    /// Waits for `notify`, or for the running task to be cancelled, after which
    /// a `notify` that comes late does nothing.
    pub(crate) fn park(&self) -> Result<(), Cancelled> {
        match self {
            Notify::Task(waker) => {
                crate::stdout::flush_before_wait();
                task::suspend_cancellable(waker)
            }
            Notify::Thread(..) => {
                self.park_through();
                Ok(())
            }
        }
    }

    /// Waits for `notify`, even in a task that is cancelled.
    pub(crate) fn park_through(&self) {
        crate::stdout::flush_before_wait();
        match self {
            Notify::Task(_) => task::suspend_current(),
            Notify::Thread(_, notified) => {
                while !notified.load(Ordering::Acquire) {
                    std::thread::park();
                }
            }
        }
    }

    /// Whether both wake the same wait.
    pub(crate) fn same(&self, other: &Self) -> bool {
        match (self, other) {
            (Notify::Task(left), Notify::Task(right)) => left.same(right),
            (Notify::Thread(_, left), Notify::Thread(_, right)) => Arc::ptr_eq(left, right),
            _ => false,
        }
    }

    /// Ends a wait whose every registration has been taken back. A wakeup that
    /// `park` did not consume is taken here, or it would end the caller's
    /// next, unrelated wait.
    pub(crate) fn finish(&self, parked: bool) {
        if let Notify::Task(waker) = self
            && !parked
            && waker.fired()
        {
            task::suspend_current();
        }
    }
}

/// The tasks and threads that wait on one side of a channel, in the order they
/// started to.
#[derive(Default)]
pub(crate) struct Waiters(Mutex<VecDeque<Notify>>);

impl Waiters {
    fn lock(&self) -> MutexGuard<'_, VecDeque<Notify>> {
        self.0.lock().expect("channel waiter lock is never held across a panic")
    }

    /// The caller holds the channel's queue lock, so that no change is missed
    /// between finding nothing to do and waiting.
    pub(crate) fn add(&self, waiter: &Notify) {
        self.lock().push_back(waiter.clone());
    }

    /// Once this returns, `waiter` has either been notified already or never
    /// will be: the lock is held while notifying.
    pub(crate) fn remove(&self, waiter: &Notify) {
        self.lock().retain(|other| !other.same(waiter));
    }

    /// Wakes the first one. If it then leaves without what it was woken for, it
    /// has to wake the next.
    pub(crate) fn wake_one(&self) {
        let mut waiters = self.lock();
        if let Some(first) = waiters.pop_front() {
            first.notify();
        }
    }

    pub(crate) fn wake_all(&self) {
        for waiter in self.lock().drain(..) {
            waiter.notify();
        }
    }
}
