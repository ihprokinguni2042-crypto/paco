#![cfg(target_os = "linux")]
//! In a process of its own, because it counts what all the threads do.

use std::time::Duration;

fn context_switches() -> u64 {
    let threads = std::fs::read_dir("/proc/self/task").expect("Linux has it");
    // A thread may end before its file is read.
    let statuses = threads.filter_map(|thread| std::fs::read_to_string(thread.ok()?.path().join("status")).ok());
    let of_thread = |status: String| -> u64 {
        let counts = status.lines().filter(|line| line.contains("ctxt_switches"));
        counts.filter_map(|line| line.rsplit('\t').next()?.parse::<u64>().ok()).sum()
    };
    statuses.map(of_thread).sum()
}

#[test]
fn idle_workers_sleep() {
    let runtime = paco_runtime::Runtime::new(10);
    paco_runtime::spawn(&runtime, || ()).join().unwrap();
    std::thread::sleep(Duration::from_millis(100));
    let before = context_switches();
    assert!(before > 0);
    std::thread::sleep(Duration::from_secs(1));
    let switches = context_switches() - before;
    assert!(switches < 100, "{switches} context switches in a second");
}
