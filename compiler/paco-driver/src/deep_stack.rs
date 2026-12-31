//! A stack that holds the deepest tree the parser accepts.

use std::cell::Cell;

use crate::{DENY_WARNINGS, GENERATED, LINKS};

/// Enough for `MAX_NESTING` and `MAX_CHAIN` (`paco-syntax`) in an unoptimised
/// compiler. It is address space: a program only pays for the pages it touches.
#[cfg(target_pointer_width = "64")]
const STACK_SIZE: usize = 1 << 30;
#[cfg(not(target_pointer_width = "64"))]
const STACK_SIZE: usize = 256 << 20;

thread_local! {
    static IS_DEEP: Cell<bool> = const { Cell::new(false) };
}

/// Runs `work` where a pass can recurse over any tree the parser accepts. The
/// caller's thread waits, and a panic in `work` goes on in it.
pub fn with_deep_stack<T: Send>(work: impl FnOnce() -> T + Send) -> T {
    if IS_DEEP.get() {
        return work();
    }
    let deny_warnings = DENY_WARNINGS.get();
    let on_deep_stack = || {
        IS_DEEP.set(true);
        DENY_WARNINGS.set(deny_warnings);
        (work(), LINKS.get(), GENERATED.get())
    };
    let outcome = std::thread::scope(|scope| {
        let builder = std::thread::Builder::new().name("paco".to_string()).stack_size(STACK_SIZE);
        builder.spawn_scoped(scope, on_deep_stack).expect("a thread for the compiler").join()
    });
    match outcome {
        Ok((value, links, generated)) => {
            LINKS.set(LINKS.get() + links);
            if links > 0 {
                GENERATED.set(generated);
            }
            value
        }
        Err(panic) => std::panic::resume_unwind(panic),
    }
}
