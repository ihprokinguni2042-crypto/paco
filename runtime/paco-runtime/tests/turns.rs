//! Which of the tasks that wait on a channel goes on, and that none of them is
//! left behind.

use std::sync::{Arc, mpsc};
use std::time::Duration;

use paco_runtime::raw_channel::{Receiver, Sender};
use paco_runtime::select::{Arm, Limit, select};
use paco_runtime::{Runtime, raw_channel, spawn, spawn_in};

fn channel(runtime: &Runtime, capacity: usize) -> (Sender, Arc<Receiver>) {
    let (sender, receiver) = raw_channel::channel(runtime, capacity, 8, 8, None);
    (sender, Arc::new(receiver))
}

fn send(sender: &Sender, value: i64) -> bool {
    // SAFETY: `value` is one readable element.
    unsafe { sender.send((&raw const value).cast()) }
}

fn recv(receiver: &Receiver) -> Option<i64> {
    let mut out = 0i64;
    // SAFETY: `out` is one writable element.
    unsafe { receiver.recv((&raw mut out).cast()) }.then_some(out)
}

/// The arm that runs, out of one for each receiver.
fn recv_any(runtime: &Runtime, receivers: &[&Receiver]) -> usize {
    let mut out = 0i64;
    let slot: *mut u8 = (&raw mut out).cast();
    let arms: Vec<_> = receivers.iter().map(|receiver| Arm::Recv(receiver, slot)).collect();
    // SAFETY: `slot` is one writable element, and one arm at most writes it.
    unsafe { select(runtime, &arms, Limit::None) }.expect("nothing limits the wait").0
}

/// Keeps the only worker busy until the result is dropped. The tasks started
/// before have run by then, as far as they could.
fn occupy(runtime: &Runtime) -> mpsc::Sender<()> {
    let (release, released) = mpsc::channel();
    let (occupied, is_occupied) = mpsc::channel();
    drop(spawn(runtime, move || {
        occupied.send(()).expect("the test waits for it");
        released.recv().expect_err("nothing is sent");
    }));
    is_occupied.recv().expect("the task runs");
    release
}

/// Fails if `test` still waits after a while.
fn ends(test: impl FnOnce() + Send + 'static) {
    let (done, is_done) = mpsc::channel();
    std::thread::spawn(move || {
        test();
        done.send(()).expect("the test waits for it");
    });
    is_done.recv_timeout(Duration::from_secs(20)).expect("the test ends, and without a panic");
}

#[test]
fn the_first_to_wait_gets_the_first_value() {
    ends(|| {
        let runtime = Runtime::new(1);
        let (sender, receiver) = channel(&runtime, 1);
        let tasks: Vec<_> = (0..8).map(|_| receiver.clone()).map(|from| spawn(&runtime, move || recv(&from))).collect();
        drop(occupy(&runtime));
        (0..8).for_each(|value| assert!(send(&sender, value)));
        let received: Vec<_> = tasks.iter().map(|task| task.join().expect("no task panics")).collect();
        assert_eq!(received, (0..8).map(Some).collect::<Vec<_>>());
    });
}

#[test]
fn a_cancelled_receiver_leaves_the_value_to_the_next() {
    ends(|| {
        let runtime = Runtime::new(1);
        let (sender, receiver) = channel(&runtime, 1);
        let (from, next_from) = (receiver.clone(), receiver);
        let scope = runtime.open_scope();
        let cancelled = spawn_in(&runtime, &scope, move || recv(&from));
        let next = spawn_in(&runtime, runtime.root_scope(), move || recv(&next_from));
        let busy = occupy(&runtime);
        assert!(send(&sender, 7));
        scope.cancel();
        drop(busy);
        assert!(cancelled.join().expect_err("the scope was cancelled").cancelled);
        assert_eq!(next.join().expect("no task panics"), Some(7));
        scope.close();
    });
}

#[test]
fn a_cancelled_sender_leaves_the_room_to_the_next() {
    ends(|| {
        let runtime = Runtime::new(1);
        let (sender, receiver) = channel(&runtime, 1);
        let (to, next_to) = (sender.clone(), sender.clone());
        assert!(send(&sender, 1));
        let scope = runtime.open_scope();
        let cancelled = spawn_in(&runtime, &scope, move || send(&to, 2));
        let next = spawn_in(&runtime, runtime.root_scope(), move || send(&next_to, 3));
        let busy = occupy(&runtime);
        assert_eq!(recv(&receiver), Some(1));
        scope.cancel();
        drop(busy);
        assert!(cancelled.join().expect_err("the scope was cancelled").cancelled);
        assert_eq!(recv(&receiver), Some(3));
        assert!(next.join().expect("no task panics"));
        scope.close();
    });
}

#[test]
fn a_select_that_runs_another_arm_leaves_the_value_to_the_next() {
    ends(|| {
        let runtime = Arc::new(Runtime::new(1));
        let mut others = 0;
        for _ in 0..64 {
            let (left_sender, left) = channel(&runtime, 1);
            let (right_sender, right) = channel(&runtime, 1);
            let (selecting, from) = (runtime.clone(), left.clone());
            let selects = spawn(&runtime, move || recv_any(&selecting, &[&from, &right]));
            let next = spawn(&runtime, move || recv(&left));
            let busy = occupy(&runtime);
            assert!(send(&left_sender, 1) && send(&right_sender, 2));
            drop(busy);
            if selects.join().expect("no task panics") == 1 {
                others += 1;
            } else {
                assert!(send(&left_sender, 1));
            }
            assert_eq!(next.join().expect("no task panics"), Some(1));
        }
        assert!(others > 0, "the arms are equally likely");
    });
}

/// Both values wake the `select`, which takes one.
#[test]
fn a_select_with_a_channel_in_two_arms_leaves_a_value_to_the_next() {
    ends(|| {
        let runtime = Arc::new(Runtime::new(1));
        let (sender, receiver) = channel(&runtime, 2);
        let (selecting, from) = (runtime.clone(), receiver.clone());
        let selects = spawn(&runtime, move || recv_any(&selecting, &[&from, &from]));
        let next = spawn(&runtime, move || recv(&receiver));
        let busy = occupy(&runtime);
        assert!(send(&sender, 1) && send(&sender, 2));
        drop(busy);
        selects.join().expect("no task panics");
        assert_eq!(next.join().expect("no task panics"), Some(2));
    });
}

#[test]
fn a_thread_that_wakes_up_for_no_reason_waits_once() {
    ends(|| {
        let runtime = Runtime::new(1);
        let (sender, receiver) = channel(&runtime, 1);
        let (from, next_from) = (receiver.clone(), receiver);
        let pause = || std::thread::sleep(Duration::from_millis(10));
        let first = std::thread::spawn(move || recv(&from));
        for _ in 0..3 {
            pause();
            first.thread().unpark();
        }
        let second = std::thread::spawn(move || recv(&next_from));
        pause();
        assert!(send(&sender, 1) && send(&sender, 2));
        let received = [first, second].map(|thread| thread.join().expect("no thread panics"));
        assert!(received == [Some(1), Some(2)] || received == [Some(2), Some(1)], "{received:?}");
    });
}
