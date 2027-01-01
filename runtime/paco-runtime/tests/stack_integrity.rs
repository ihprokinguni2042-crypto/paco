use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use paco_runtime::{Runtime, spawn};

fn sum_to(n: u64, frame_padding: [u64; 64]) -> u64 {
    if n == 0 { frame_padding.iter().sum::<u64>().min(1) } else { n + sum_to(n - 1, frame_padding) }
}

#[test]
fn deep_recursion_does_not_corrupt_the_task_stack() {
    let runtime = Runtime::new(1);
    let handle = spawn(&runtime, || sum_to(500, [7; 64]));
    assert_eq!(handle.join().unwrap(), (500 * 501) / 2 + 1);
}

#[test]
fn a_suspend_resume_cycle_preserves_local_stack_state() {
    let runtime = Runtime::new(2);
    let handle = spawn(&runtime, || {
        let canary = [0x1234_5678_9abc_def0_u64; 16];
        paco_runtime::yield_now();
        assert!(canary.iter().all(|&v| v == 0x1234_5678_9abc_def0));
        canary[0]
    });
    assert_eq!(handle.join().unwrap(), 0x1234_5678_9abc_def0);
}

/// More tasks live at once than the stacks that are kept, and each round runs
/// on what the one before it left.
#[test]
fn tasks_on_the_stacks_of_others_keep_their_own_state() {
    let runtime = Runtime::new(2);
    for round in 0..3 {
        let all_started = Arc::new(AtomicBool::new(false));
        let tasks: Vec<_> = (0..600)
            .map(|task| {
                let all_started = all_started.clone();
                spawn(&runtime, move || {
                    let canary = [round * 1000 + task; 16];
                    while !all_started.load(Ordering::Acquire) {
                        paco_runtime::yield_now();
                    }
                    assert_eq!(sum_to(500, [7; 64]), (500 * 501) / 2 + 1);
                    assert!(std::hint::black_box(&canary).iter().all(|&value| value == round * 1000 + task));
                    canary[0]
                })
            })
            .collect();
        all_started.store(true, Ordering::Release);
        for (task, handle) in (0..).zip(tasks) {
            assert_eq!(handle.join().unwrap(), round * 1000 + task);
        }
    }
}
