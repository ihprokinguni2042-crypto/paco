//! Which worker runs a task, and when.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use paco_runtime::{Runtime, channel, spawn};

const TOO_LONG: Duration = Duration::from_secs(20);

/// The woken task goes to the queue of a worker that doesn't get to it.
#[test]
fn a_task_runs_while_the_one_that_woke_it_computes() {
    let runtime = Runtime::new(2);
    for _ in 0..200 {
        let (sender, receiver) = channel(&runtime, 1);
        let ran = Arc::new(AtomicBool::new(false));
        let seen = ran.clone();
        let woken = spawn(&runtime, move || {
            receiver.recv().unwrap();
            seen.store(true, Ordering::Release);
        });
        let waking = spawn(&runtime, move || {
            sender.send(1).unwrap();
            let start = Instant::now();
            while !ran.load(Ordering::Acquire) {
                assert!(start.elapsed() < TOO_LONG, "the woken task never ran");
            }
        });
        waking.join().unwrap();
        woken.join().unwrap();
    }
}

/// Waits, without suspending, until `count` is 2.
fn compute_until_both(count: &AtomicUsize) {
    let start = Instant::now();
    while count.load(Ordering::Acquire) < 2 {
        assert!(start.elapsed() < TOO_LONG, "a woken task never ran");
    }
}

/// One idle worker looks after both woken tasks, and can run only one.
#[test]
fn two_tasks_run_while_the_ones_that_woke_them_compute() {
    let runtime = Runtime::new(4);
    for _ in 0..2_000 {
        let ready = Arc::new(AtomicUsize::new(0));
        let ran = Arc::new(AtomicUsize::new(0));
        let mut tasks = Vec::new();
        for _ in 0..2 {
            let (sender, receiver) = channel(&runtime, 1);
            let woken_ran = ran.clone();
            tasks.push(spawn(&runtime, move || {
                receiver.recv().unwrap();
                woken_ran.fetch_add(1, Ordering::AcqRel);
                compute_until_both(&woken_ran);
            }));
            let (ready, ran) = (ready.clone(), ran.clone());
            tasks.push(spawn(&runtime, move || {
                ready.fetch_add(1, Ordering::AcqRel);
                compute_until_both(&ready);
                sender.send(1).unwrap();
                compute_until_both(&ran);
            }));
        }
        tasks.iter().for_each(|task| task.join().unwrap());
    }
}

/// The idle worker that looks after the woken task gets another one first.
#[test]
fn a_woken_task_runs_when_another_arrives_from_outside() {
    let runtime = Runtime::new(3);
    for round in 0..3_000 {
        let (sender, receiver) = channel(&runtime, 1);
        let woke = Arc::new(AtomicBool::new(false));
        let ran = Arc::new(AtomicUsize::new(0));
        let compute = |ran: &Arc<AtomicUsize>| {
            let ran = ran.clone();
            move || {
                let start = Instant::now();
                while ran.load(Ordering::Acquire) == 0 {
                    assert!(start.elapsed() < TOO_LONG, "the woken task never ran");
                }
            }
        };
        let (woken_ran, waking_woke) = (ran.clone(), woke.clone());
        let (waking_computes, outside_computes) = (compute(&ran), compute(&ran));
        let woken = spawn(&runtime, move || {
            receiver.recv().unwrap();
            woken_ran.store(1, Ordering::Release);
        });
        let waking = spawn(&runtime, move || {
            sender.send(1).unwrap();
            waking_woke.store(true, Ordering::Release);
            waking_computes();
        });
        while !woke.load(Ordering::Acquire) {
            std::hint::spin_loop();
        }
        // Up to the length of a nap, so it arrives at each moment of one.
        for _ in 0..round % 64 * 16 {
            std::hint::spin_loop();
        }
        let outside = spawn(&runtime, outside_computes);
        for task in [woken, waking, outside] {
            task.join().unwrap();
        }
    }
}

/// Each wakes the other, so the only worker always has a task in its queue.
#[test]
fn two_tasks_that_wake_each_other_leave_a_turn_to_a_third() {
    let runtime = Runtime::new(1);
    let stop = Arc::new(AtomicBool::new(false));
    let (ping, pinged) = channel(&runtime, 1);
    let (pong, ponged) = channel(&runtime, 1);
    let stopped = stop.clone();
    let first = spawn(&runtime, move || {
        let start = Instant::now();
        while !stopped.load(Ordering::Acquire) {
            assert!(start.elapsed() < TOO_LONG, "the third task never ran");
            ping.send(1).unwrap();
            ponged.recv().unwrap();
        }
    });
    let second = spawn(&runtime, move || while pinged.recv().is_ok_and(|value| pong.send(value).is_ok()) {});
    std::thread::sleep(Duration::from_millis(20));
    spawn(&runtime, move || stop.store(true, Ordering::Release)).join().unwrap();
    first.join().unwrap();
    second.join().unwrap();
}

/// A worker that parks just as a task arrives has nothing else to wake it.
#[test]
fn a_task_that_arrives_as_the_workers_park_still_runs() {
    for workers in [1, 2, 4] {
        let runtime = Runtime::new(workers);
        let (to_task, from_main) = channel(&runtime, 1);
        let (to_main, from_task) = channel(&runtime, 1);
        let echo = spawn(&runtime, move || while from_main.recv().is_ok_and(|value| to_main.send(value).is_ok()) {});
        for round in 0..10_000 {
            to_task.send(round).unwrap();
            assert_eq!(from_task.recv().unwrap(), round);
            // From nothing to a few microseconds, so the next one arrives at
            // each step of a worker that parks.
            for _ in 0..round % 64 * 8 {
                std::hint::spin_loop();
            }
            if round % 4 == 0 {
                assert_eq!(spawn(&runtime, move || round).join().unwrap(), round);
            }
        }
        drop(to_task);
        echo.join().unwrap();
    }
}

#[test]
fn a_runtime_stops_while_its_workers_park() {
    for round in 0..300 {
        let runtime = Runtime::new(4);
        if round % 2 == 0 {
            spawn(&runtime, || ()).join().unwrap();
        }
        drop(runtime);
    }
}

/// The tasks of each round arrive as those of the round before end, when some
/// workers look for one and others park.
#[test]
fn as_many_tasks_as_workers_run_at_the_same_time() {
    const WORKERS: usize = 6;
    let runtime = Runtime::new(WORKERS);
    let mut tasks = Vec::new();
    for _ in 0..20_000 {
        let running = Arc::new(AtomicUsize::new(0));
        let all_run = |running: &AtomicUsize| {
            let start = Instant::now();
            while running.load(Ordering::Acquire) < WORKERS {
                assert!(start.elapsed() < TOO_LONG, "a task waits for a worker that computes");
            }
        };
        let before = std::mem::take(&mut tasks);
        tasks.extend((0..WORKERS).map(|_| {
            let running = running.clone();
            spawn(&runtime, move || {
                running.fetch_add(1, Ordering::AcqRel);
                all_run(&running);
            })
        }));
        all_run(&running);
        before.iter().for_each(|task: &paco_runtime::JoinHandle<()>| task.join().unwrap());
    }
    tasks.iter().for_each(|task| task.join().unwrap());
}

/// One worker takes many tasks of the global queue at once.
#[test]
fn every_worker_gets_a_part_of_a_batch() {
    let runtime = Runtime::new(4);
    let running = Arc::new(AtomicUsize::new(0));
    let most = Arc::new(AtomicUsize::new(0));
    let start = Instant::now();
    let tasks: Vec<_> = (0..64)
        .map(|_| {
            let (running, most) = (running.clone(), most.clone());
            spawn(&runtime, move || {
                most.fetch_max(running.fetch_add(1, Ordering::AcqRel) + 1, Ordering::AcqRel);
                while most.load(Ordering::Acquire) < 4 && start.elapsed() < TOO_LONG {
                    std::hint::spin_loop();
                }
                running.fetch_sub(1, Ordering::AcqRel);
            })
        })
        .collect();
    for task in tasks {
        task.join().unwrap();
    }
    assert_eq!(most.load(Ordering::Acquire), 4);
}
