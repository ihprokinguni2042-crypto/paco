//! Waiting on several channels at once, for the compiler's `select`.

use std::hash::{BuildHasher, Hasher, RandomState};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use crate::raw_channel::{Receiver, Sender};
use crate::scheduler::Runtime;
use crate::scope::check_cancelled;
use crate::sync::Notify;

/// One channel arm of a `select`.
pub enum Arm<'a> {
    /// Receives into the pointer.
    Recv(&'a Receiver, *mut u8),
    /// Sends the value behind the pointer.
    Send(&'a Sender, *const u8),
}

impl Arm<'_> {
    /// # Safety
    /// As for [`select`].
    unsafe fn attempt(&self, waiter: Option<&Notify>) -> Option<bool> {
        match *self {
            // SAFETY: the caller guarantees the pointer.
            Arm::Recv(receiver, out) => unsafe { receiver.try_recv(out, waiter) },
            // SAFETY: as above.
            Arm::Send(sender, value) => unsafe { sender.try_send(value, waiter) },
        }
    }

    fn stop_waiting(&self, waiter: &Notify) {
        match self {
            Arm::Recv(receiver, _) => receiver.stop_waiting(waiter),
            Arm::Send(sender, _) => sender.stop_waiting(waiter),
        }
    }

    fn pass_on(&self) {
        match self {
            Arm::Recv(receiver, _) => receiver.pass_on(),
            Arm::Send(sender, _) => sender.pass_on(),
        }
    }
}

/// How long a `select` may wait.
#[derive(Clone, Copy)]
pub enum Limit {
    /// Until an arm can proceed.
    None,
    /// Not at all: the arms are tried once.
    TryOnce,
    After(Duration),
}

/// Runs one of `arms` that can proceed, picked uniformly at random, waiting
/// for one within `limit`. Returns its index and whether its channel took or
/// gave a value (`false` when it is closed), or `None` when no arm could
/// proceed in time. An arm that is ready when the limit is noticed still wins.
/// When the task is cancelled no arm runs, and it is unwinding on return.
///
/// # Safety
/// Each arm's pointer must hold for its channel's element what
/// [`Receiver::recv`] or [`Sender::send`] asks. A value to send stays the
/// caller's unless its arm is the one returned.
pub unsafe fn select(runtime: &Runtime, arms: &[Arm<'_>], limit: Limit) -> Option<(usize, bool)> {
    if check_cancelled() {
        return None;
    }
    let deadline = match limit {
        // A deadline past what the clock can hold never comes.
        Limit::After(limit) => Instant::now().checked_add(limit),
        Limit::None | Limit::TryOnce => None,
    };
    let mut order: Vec<usize> = (0..arms.len()).collect();
    // A channel wakes one waiter for each change. The arms that don't run may
    // have been woken for one that another waiter can use.
    let pass_on = |chosen: Option<usize>| {
        arms.iter().enumerate().filter(|(index, _)| Some(*index) != chosen).for_each(|(_, arm)| arm.pass_on());
    };
    let mut waited = false;
    loop {
        // Read before the arms are tried, so that they get a last chance.
        let expired = matches!(limit, Limit::TryOnce) || deadline.is_some_and(|deadline| deadline <= Instant::now());
        // SAFETY: the caller's guarantee; so for the call below.
        let chosen = unsafe { attempt_any(arms, &mut order, None) };
        if chosen.is_some() || expired {
            if waited {
                pass_on(chosen.map(|(index, _)| index));
            }
            return chosen;
        }

        let notify = Notify::current(runtime.shared());
        // SAFETY: as above.
        let chosen = unsafe { attempt_any(arms, &mut order, Some(&notify)) };
        let timer =
            deadline.filter(|_| chosen.is_none()).map(|deadline| runtime.io().add_timer(deadline, notify.clone()));
        let parked = chosen.is_none();
        let wait = if parked { notify.park() } else { Ok(()) };
        arms.iter().for_each(|arm| arm.stop_waiting(&notify));
        if let Some(timer) = timer {
            runtime.io().cancel_timer(&timer);
        }
        notify.finish(parked);
        if let Err(cancelled) = wait {
            pass_on(None);
            cancelled.unwind();
            return None;
        }
        if let Some((index, _)) = chosen {
            pass_on(Some(index));
            return chosen;
        }
        waited = true;
    }
}

/// Tries the arms in a fresh random order and stops at the first that can
/// proceed, which makes each ready arm equally likely.
///
/// # Safety
/// As for [`select`].
unsafe fn attempt_any(arms: &[Arm<'_>], order: &mut [usize], waiter: Option<&Notify>) -> Option<(usize, bool)> {
    shuffle(order);
    // SAFETY: the caller's guarantee.
    order.iter().find_map(|&index| unsafe { arms[index].attempt(waiter) }.map(|moved| (index, moved)))
}

fn shuffle(order: &mut [usize]) {
    for last in (1..order.len()).rev() {
        order.swap(last, random_below(last + 1));
    }
}

/// A number below `bound`, from a SplitMix64 sequence that every thread draws
/// from. It only has to be fair, not hard to guess.
fn random_below(bound: usize) -> usize {
    static STATE: OnceLock<AtomicU64> = OnceLock::new();
    const STEP: u64 = 0x9E37_79B9_7F4A_7C15;
    let state = STATE.get_or_init(|| AtomicU64::new(RandomState::new().build_hasher().finish()));
    let mut bits = state.fetch_add(STEP, Ordering::Relaxed).wrapping_add(STEP);
    bits = (bits ^ (bits >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    bits = (bits ^ (bits >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    bits ^= bits >> 31;
    ((u128::from(bits) * bound as u128) >> 64) as usize
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::raw_channel::channel;
    use crate::spawn;
    use std::sync::Arc;

    fn i64_channel(runtime: &Runtime, capacity: usize) -> (Sender, Receiver) {
        channel(runtime, capacity, 8, 8, None)
    }

    fn send(sender: &Sender, value: i64) -> bool {
        // SAFETY: `value` is one readable element.
        unsafe { sender.send((&raw const value).cast()) }
    }

    fn recv_from(runtime: &Runtime, receivers: &[&Receiver], limit: Limit) -> Option<(usize, Option<i64>)> {
        let mut out = 0i64;
        let slot: *mut u8 = (&raw mut out).cast();
        let arms: Vec<Arm<'_>> = receivers.iter().map(|receiver| Arm::Recv(receiver, slot)).collect();
        // SAFETY: `slot` is one writable element, and one arm at most writes it.
        let chosen = unsafe { select(runtime, &arms, limit) };
        chosen.map(|(index, moved)| (index, moved.then_some(out)))
    }

    #[test]
    fn it_takes_the_arm_that_is_ready() {
        let runtime = Runtime::new(1);
        let (_empty, first) = i64_channel(&runtime, 1);
        let (sender, second) = i64_channel(&runtime, 1);
        send(&sender, 7);
        assert_eq!(recv_from(&runtime, &[&first, &second], Limit::None), Some((1, Some(7))));
        assert_eq!(recv_from(&runtime, &[&first, &second], Limit::TryOnce), None);
        sender.close();
        assert_eq!(recv_from(&runtime, &[&first, &second], Limit::None), Some((1, None)));
    }

    #[test]
    fn it_gives_up_at_the_limit_and_takes_a_ready_arm_at_a_zero_limit() {
        let runtime = Runtime::new(1);
        let (sender, receiver) = i64_channel(&runtime, 1);
        assert_eq!(recv_from(&runtime, &[&receiver], Limit::After(Duration::from_millis(5))), None);
        assert_eq!(recv_from(&runtime, &[], Limit::After(Duration::from_millis(1))), None);
        send(&sender, 1);
        assert_eq!(recv_from(&runtime, &[&receiver], Limit::After(Duration::ZERO)), Some((0, Some(1))));
        assert_eq!(recv_from(&runtime, &[&receiver], Limit::After(Duration::ZERO)), None);
    }

    #[test]
    fn a_send_arm_proceeds_when_a_receiver_makes_room() {
        let runtime = Arc::new(Runtime::new(2));
        let (sender, receiver) = i64_channel(&runtime, 1);
        send(&sender, 1);
        let taking = spawn(&runtime, move || {
            crate::yield_now();
            let mut taken = [0i64; 2];
            for slot in &mut taken {
                // SAFETY: `slot` is one writable element.
                assert!(unsafe { receiver.recv((slot as *mut i64).cast()) });
            }
            taken
        });
        let offered = 2i64;
        let arms = [Arm::Send(&sender, (&raw const offered).cast())];
        // SAFETY: `offered` is one readable element.
        assert_eq!(unsafe { select(&runtime, &arms, Limit::None) }, Some((0, true)));
        assert_eq!(taking.join().expect("the receiving task does not panic"), [1, 2]);
    }

    #[test]
    fn a_value_not_sent_stays_with_the_caller() {
        let runtime = Runtime::new(1);
        let (full, _full_receiver) = i64_channel(&runtime, 1);
        let (closed, gone) = i64_channel(&runtime, 1);
        send(&full, 1);
        let offered = 2i64;
        let value: *const u8 = (&raw const offered).cast();
        // SAFETY: `offered` is one readable element; so for the call below.
        assert_eq!(unsafe { select(&runtime, &[Arm::Send(&full, value)], Limit::TryOnce) }, None);
        drop(gone);
        let arms = [Arm::Send(&full, value), Arm::Send(&closed, value)];
        // SAFETY: as above.
        assert_eq!(unsafe { select(&runtime, &arms, Limit::None) }, Some((1, false)));
    }

    #[test]
    fn ready_arms_are_equally_likely() {
        const ROUNDS: usize = 10_000;
        let runtime = Runtime::new(1);
        let (_empty, never) = i64_channel(&runtime, 1);
        let (first_sender, first) = i64_channel(&runtime, 1);
        let (second_sender, second) = i64_channel(&runtime, 1);
        send(&first_sender, 0);
        send(&second_sender, 0);
        let mut wins = [0usize; 3];
        for _ in 0..ROUNDS {
            let (index, _) = recv_from(&runtime, &[&never, &first, &second], Limit::None).expect("two arms are ready");
            wins[index] += 1;
            send(if index == 1 { &first_sender } else { &second_sender }, 0);
        }
        assert_eq!(wins[0], 0);
        for ready in &wins[1..] {
            assert!((ROUNDS * 45 / 100..ROUNDS * 55 / 100).contains(ready), "{wins:?}");
        }
    }

    /// Two producers race two selecting tasks, with short limits, so that
    /// wakeups arrive before, during and after each wait.
    #[test]
    fn no_value_is_lost_and_no_wakeup_outlives_its_select() {
        const VALUES: i64 = 5_000;
        let runtime = Arc::new(Runtime::new(4));
        let (left_sender, left) = i64_channel(&runtime, 1);
        let (right_sender, right) = i64_channel(&runtime, 2);
        let producers: Vec<_> = [left_sender, right_sender]
            .into_iter()
            .map(|sender| spawn(&runtime, move || (1..=VALUES).for_each(|value| assert!(send(&sender, value)))))
            .collect();
        let receivers = Arc::new((left, right));
        let consumers: Vec<_> = (0..2)
            .map(|_| {
                let (selecting, receivers) = (runtime.clone(), receivers.clone());
                spawn(&runtime, move || {
                    let (mut sum, mut open) = (0, vec![&receivers.0, &receivers.1]);
                    while !open.is_empty() {
                        match recv_from(&selecting, &open, Limit::After(Duration::from_micros(20))) {
                            Some((_, Some(value))) => sum += value,
                            Some((closed, None)) => drop(open.remove(closed)),
                            None => {}
                        }
                    }
                    sum
                })
            })
            .collect();
        for producer in producers {
            producer.join().expect("a producer does not panic");
        }
        let total: i64 = consumers.into_iter().map(|task| task.join().expect("a consumer does not panic")).sum();
        assert_eq!(total, VALUES * (VALUES + 1));
    }
}
