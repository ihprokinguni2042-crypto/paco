//! Paco runtime: M:N task scheduler and channels.

mod blocking;
mod cell_lock;
mod channel;
mod float;
mod io;
mod join;
mod locals;
mod overflow;
pub mod raw_channel;
mod scheduler;
mod scope;
pub mod select;
mod sigpipe;
pub mod sort;
mod stack;
mod stdout;
mod sync;
mod task;
pub mod text;

pub use cell_lock::{Access, Poison, is_poisoned, unlock_cell};
pub use channel::{Receiver, RecvError, SendError, Sender, channel};
pub use float::{FLOAT_CODE_F32, FLOAT_CODE_F64, float_from_f64, float_from_int, float_to_f64, format_float_code};
#[cfg(unix)]
pub use io::Interest;
pub use io::{Signal, Source, Wake};
pub use join::{JoinHandle, TaskPanic, spawn, spawn_in, spawn_selected};
pub use locals::{
    Release, enter_cleanup, innermost_recording, leave_cleanup, paco_rt_unwinding_count, start_recording,
    start_unwinding, stop_recording, take_unwinding, unwinding,
};
pub use overflow::watch_main_thread;
pub use scheduler::Runtime;
pub use scope::{Scope, cancelled, check_cancelled, start_task};
pub use sigpipe::without_sigpipe;
pub use stack::{InvalidStackSize, set_next_stack_size, set_stack_size};
pub use stdout::{flush_stdout, try_flush_stdout, write_line, write_stdout};
pub use task::yield_now;
