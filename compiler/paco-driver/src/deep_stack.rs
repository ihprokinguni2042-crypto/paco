//! A stack that holds the deepest tree the parser accepts.

use std::cell::Cell;

use crate::{DENY_WARNINGS, GENERATED, LINKS};

/// Enough for `MAX_NESTING` and `MAX_CHAIN` (`paco-syntax`), many times over. An
/// unoptimised compiler has larger frames. It is address space: a program only
/// pays for the pages it touches.
const STACK_SIZE: usize = if !cfg!(debug_assertions) {
    128 << 20
} else if cfg!(target_pointer_width = "64") {
    1 << 30
} else {
    256 << 20
};

thread_local! {
    static IS_DEEP: Cell<bool> = const { Cell::new(false) };
}

/// Runs `work` where a pass can recurse over any tree the parser accepts. The
/// caller's thread waits, and a panic in `work` goes on in it. An error when the
/// system refuses the stack.
pub fn with_deep_stack<T: Send>(work: impl FnOnce() -> T + Send) -> Result<T, String> {
    if IS_DEEP.get() {
        return Ok(work());
    }
    let deny_warnings = DENY_WARNINGS.get();
    let on_deep_stack = || {
        IS_DEEP.set(true);
        DENY_WARNINGS.set(deny_warnings);
        (work(), LINKS.get(), GENERATED.get())
    };
    let outcome = std::thread::scope(|scope| {
        let builder = std::thread::Builder::new().name("paco".to_string()).stack_size(STACK_SIZE);
        builder.spawn_scoped(scope, on_deep_stack).map(|thread| thread.join())
    });
    match outcome.map_err(|error| no_stack(&error))? {
        Ok((value, links, generated)) => {
            LINKS.set(LINKS.get() + links);
            if links > 0 {
                GENERATED.set(generated);
            }
            Ok(value)
        }
        Err(panic) => std::panic::resume_unwind(panic),
    }
}

fn no_stack(error: &std::io::Error) -> String {
    format!(
        "error: the system did not give the compiler the {} MiB of address space that it needs: {error}\n\
         note: a limit on address space can be the reason, such as the one that `ulimit -v` sets",
        STACK_SIZE >> 20
    )
}
