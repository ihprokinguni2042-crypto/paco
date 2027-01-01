# Concurrency

`spawn f(x)` runs a function in a new task. Tasks are cheap, and thousands of them
share a few threads. There is no `async`: a task that waits for a socket, a timer, a
channel or a `join` lets another one run.

```paco
module main;

fn fetch(id: i64) -> i64 {
    if id == 3 {
        panic("no such id");
    }
    id * 10
}

fn main() {
    let mut handles = Vec::new();
    for id in 1..=3 {
        handles.push(spawn fetch(id));
    }
    for handle in handles {
        match handle.join() {
            Ok(value) => print(value),
            Err(panic) => print("task died: " + panic.message()),
        }
    }
}
```

- `h.join()` waits for the task and returns its value, or the panic that ended it.
  A panic doesn't end the other tasks or the program.
- The arguments are evaluated before the task starts, and move into it.
- `spawn { ... }` runs a block, which takes what it names.
- `join` takes the handle: it works once.
- When `main` returns, the program waits for the tasks still running. `env::exit` doesn't.

## Scopes

`scope` waits for the tasks started in it, so they can borrow what is declared outside:

```paco
module main;

use stdlib::time;

fn main() {
    let words = ["a", "b", "c"];
    let mut total = 0;
    scope(|s| {
        s.limit(2);
        s.deadline(time::Duration::seconds(5));
        let all = s.spawn(|| words.len());
        let one = s.spawn(|| 1);
        total = all.join().unwrap_or(0) + one.join().unwrap_or(0);
    });
    print(total);
}
```

- Write the closure in the `s.spawn(..)` call. It can borrow what is outside the `scope`,
  not what the closure given to `scope` declares (`PACO-E0602`): use `move` for that.
- `s.limit(n)` lets `n` of those tasks run at once; the next `s.spawn` waits. Use it where
  the number of tasks comes from outside, as in a server.
- `s.cancel()` and `s.deadline(d)` end the tasks: each unwinds where it next waits, and
  runs its drops. `join` then returns an `Err(p)` with `p.is_cancelled()`. A long
  computation asks `task::cancelled()` (`use stdlib::task`).
- A panic of a task that nobody joined becomes a panic of `scope`.
- A bare `spawn` inside the scope is waited for and cancelled too, but can't borrow.

## Channels

`channel<T>(capacity: n)` gives a sender and a receiver. A value that is sent moves
to the receiver. `send` waits while the channel is full. The capacity is at least 1.

```paco
module main;

fn produce(tx: Sender<i64>) -> Result<(), SendError> {
    for i in 0..5 {
        tx.send(i)?;
    }
    Ok(())
}

fn main() {
    let (tx, rx) = channel<i64>(capacity: 2);
    let producer = spawn produce(tx);
    for value in rx {
        print(value);
    }
    let _ = producer.join();
}
```

- `for value in rx` ends when the channel is closed: after `tx.close()`, or when the
  last sender is dropped. Move the sender into the task, so that it is dropped there,
  or drop the one you still have with `drop(tx)`.
- `rx.recv()` returns `Result<T, RecvError>`, an `Err` once the channel is closed and
  empty. `tx.send(v)` returns an `Err` when there is no receiver left.
- `tx.clone()` makes another sender, one for each task that sends. `tx.close()` closes
  the channel for all of them, so let them be dropped instead.
- Take the pair apart where you create it: `let (tx, rx) = channel<i64>(8);`.

`select` waits until one of its arms can run, and runs that one:

```paco
module main;

use stdlib::time;

fn next(jobs: &Receiver<i64>, stop: &Receiver<bool>) -> Option<i64> {
    select {
        job = jobs.recv() => job.ok(),
        _ = stop.recv() => None,
        timeout(time::Duration::millis(20)) => None,
    }
}

fn main() {
    let (tx, jobs) = channel<i64>(capacity: 4);
    let (stopper, stop) = channel<bool>(capacity: 1);
    let _ = tx.send(7);
    print(next(&jobs, &stop).unwrap_or(0));
    print(next(&jobs, &stop).unwrap_or(0));
    stopper.close();
}
```

- `v = rx.recv() =>` and `r = tx.send(x) =>` bind the `Result` of the call. A closed
  channel is ready, with an `Err`. `x` moves only if its arm runs.
- `default =>` runs when no other arm is ready, so that `select` doesn't wait.
  `timeout(d) =>` runs when none was ready for `d`.
- When several arms are ready, one is chosen at random.

A task's stack is fixed at 1 MiB, and overflowing it, or that of `main`, ends the
program. Don't recurse without a bound. Work that has to recurse deeper goes in a task
with a stack of its own (`use stdlib::task`):

```paco
module main;

use stdlib::task;

fn depth(n: i64) -> i64 {
    if n == 0 { 0 } else { depth(n - 1) + 1 }
}

fn main() {
    let found = task::with_stack(67108864, move || depth(100000)).join();
    print(found.unwrap_or(0));
}
```

The size is address space: only the pages that the work reaches use memory.
`PACO_TASK_STACK=<bytes>` changes the size of every other task.

## Shared state

Share a value with an `Arc`, and change it through a `Mutex` or a `RwLock`:

```paco
module main;

fn work(counter: Arc<Mutex<i64>>) {
    for _ in 0..100 {
        counter.update(|n| *n += 1);
    }
}

fn main() {
    let counter = Arc::new(Mutex::new(0));
    let mut handles = Vec::new();
    for _ in 0..4 {
        handles.push(spawn work(counter.clone()));
    }
    for handle in handles {
        let _ = handle.join();
    }
    print(counter.read(|n| *n));
}
```

- Change a value with `update`, which holds the lock while the closure runs. A `read`
  followed by a `set` loses what other tasks did in between.
- Tasks can `read` one `RwLock` at the same time.
- The closure may wait for a channel, a timer or I/O, and the lock stays held. Using the
  same lock in it waits forever.
- A panic inside `update` poisons the lock: `read`, `update` and `replace` then panic,
  `set` recovers it, and `is_poisoned()` tells.

## What can go to a task

Not `Rc`, `Cell`, `RefCell`, a closure without `move`, an `iter fn` in progress, a raw
pointer, or a borrow (`PACO-E0505`). Use `Arc`, `Mutex` and `move`, or a `scope`, whose
tasks can borrow.

```paco,error=E0505
module main;

fn show(names: Rc<Vec<string>>) {
    print(names.len());
}

fn main() {
    let names: Rc<Vec<string>> = Rc::new(Vec::new());
    let handle = spawn show(names);
    let _ = handle.join();
}
```

## Work that blocks a thread

A C function or a long computation keeps its thread. Run it apart from the others with
`spawn_blocking`, which returns the same handle. At most `PACO_BLOCKING_THREADS` of them
run at once, 512 by default:

```paco
module main;

fn main() {
    let limit = 1000;
    let handle = spawn_blocking(move || {
        let mut sum = 0;
        for n in 0..limit {
            sum += n;
        }
        sum
    });
    match handle.join() {
        Ok(sum) => print(sum),
        Err(panic) => print(panic.message()),
    }
}
```
