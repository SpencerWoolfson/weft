//! `weft run [--threads N] [--nodes M] program.wf`: compiles a program as `console::run` does,
//! then runs it on N threads and times the run (compiling excluded).
//!
//! As in the `runtime` binary, one thread means the single-threaded runtime, the reference, and
//! more than one means the multithreaded runtime on a fixed heap of `nodes` nodes. Both give the
//! same result and count the same interactions (`multithread::tests`), so only the time differs.
//!
//! Input and output work as in `console::run`: the input becomes part of the program
//! (`console::compile`), so both runtimes start it the same way.

use std::panic::{self, AssertUnwindSafe};
use std::time::{Duration, Instant};

use elaborator::sexp::Error;
use runtime::multithread::Runtime;
use runtime::net::{Port, Tracer};
use runtime::singlethread::{Heap, boot, reduce};

use crate::console::{self, Input};

/// The heap a run starts with when `--nodes` isn't given, the same as the `runtime` binary's.
pub const DEFAULT_NODES: usize = 1 << 20;

/// How far the heap grows when `--nodes` isn't given: 2^26 nodes, 1 GiB.
pub const MAX_NODES: usize = 1 << 26;

/// Whether a panic is the multithreaded runtime running out of heap ("… try a larger --nodes").
pub fn out_of_nodes(message: &str) -> bool {
    message.contains("try a larger --nodes")
}

/// A panic's message, when it has one.
pub fn panic_message(payload: &(dyn std::any::Any + Send)) -> Option<&str> {
    payload.downcast_ref::<String>().map(String::as_str).or_else(|| payload.downcast_ref::<&str>().copied())
}

/// A finished run: its output, as `console::run` prints it, and what the run cost.
pub struct Timed {
    pub result: String,
    pub interactions: u64,
    pub elapsed: Duration,
}

// Counts interactions on the single-threaded runtime; the multithreaded one counts per worker.
struct Count(u64);

impl Tracer for Count {
    fn interaction(&mut self, _: Port, _: Port) {
        self.0 += 1;
    }
}

/// Run `src`'s `main` on `threads` threads, with `input` as stdin. `path` only chooses the syntax.
///
/// The multithreaded runtime has a fixed heap of `nodes` nodes, and panics when it is full, with a
/// message ending "try a larger --nodes". With `nodes` given, that panic is not caught here. With
/// `None`, the run starts on `DEFAULT_NODES` and, each time the heap fills, starts again on one
/// eight times larger, up to `MAX_NODES`. Most programs fit the first heap. Creating a heap writes
/// every node, so starting large would slow every small program down.
pub fn run(path: &str, src: &str, input: Input, threads: usize, nodes: Option<usize>) -> Result<Timed, Error> {
    run_with(path, src, input, threads, nodes.unwrap_or(DEFAULT_NODES), nodes.is_none())
}

// `run`, starting on a heap of `nodes`, and growing it when `grow` is set.
fn run_with(path: &str, src: &str, input: Input, threads: usize, nodes: usize, grow: bool) -> Result<Timed, Error> {
    let c = console::compile(path, src, input)?;
    let book = &c.program.book;
    if threads <= 1 {
        let (mut net, out) = boot(book, c.entry);
        let mut count = Count(0);
        let start = Instant::now();
        reduce(&mut net, book, &mut count);
        let elapsed = start.elapsed();
        let result = console::output(&c, &net, net.heap.get(out), |p| console::chase(&net, p))?;
        Ok(Timed { result, interactions: count.0, elapsed })
    } else {
        let mut nodes = nodes;
        loop {
            // `AssertUnwindSafe`: after a panic the runtime is thrown away, never looked at again.
            let attempt = panic::catch_unwind(AssertUnwindSafe(|| {
                let mut rt = Runtime::new(book, nodes);
                let start = Instant::now();
                let interactions = rt.run(c.entry, threads);
                let elapsed = start.elapsed();
                let result = console::output(&c, &rt, rt.result(), |p| rt.resolve(p));
                (result, interactions, elapsed)
            }));
            match attempt {
                Ok((result, interactions, elapsed)) => return Ok(Timed { result: result?, interactions, elapsed }),
                Err(payload) if grow && nodes < MAX_NODES && panic_message(&*payload).is_some_and(out_of_nodes) => {
                    nodes *= 8;
                }
                Err(payload) => panic::resume_unwind(payload),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const FIB: &str = "
fn fib(n: Nat) -> Nat {
    match n {
        0 => 0,
        1 => 1,
        k => fib(k - 1) + fib(k - 2),
    }
}

fn main() -> Nat { fib(15) }
";

    // Runs `src` on 1, 2, 4 and 8 threads, checks that every run gives the same output and the same
    // interaction count, and returns the output.
    fn agree(src: &str, input: &str) -> String {
        let one = run("t.wf", src, Input::Given(&[input]), 1, None).unwrap();
        for threads in [2, 4, 8] {
            let many = run("t.wf", src, Input::Given(&[input]), threads, None).unwrap();
            assert_eq!(many.result, one.result, "{threads} threads");
            assert_eq!(many.interactions, one.interactions, "{threads} threads");
        }
        one.result
    }

    #[test]
    fn every_thread_count_agrees() {
        assert_eq!(agree(FIB, ""), "610\n");
        assert_eq!(agree("fn main() -> Vec<Nat, 4> { sort([3, 1, 4, 2]) }", ""), "[1, 2, 3, 4]\n");
    }

    #[test]
    fn reads_a_stream_on_every_thread_count() {
        let src = "
fn main(input: Stream) -> Stream {
    let (a, s) = read(input);
    let (b, s) = read(s);
    let (c, _) = read(s);
    print(a + b * c)
}
";
        assert_eq!(agree(src, "1 2 3 4"), "7\n");
        let echo = "fn main(input: Stream) -> Stream { input }";
        assert_eq!(agree(echo, "3 1 4"), "3\n1\n4\n");
        assert_eq!(agree(echo, ""), "");
    }

    #[test]
    fn reads_lines_on_every_thread_count() {
        let src = "
fn main(input: Lines) -> Lines {
    let (s, _) = readln(input);
    println(cat(s, \"!\"))
}
";
        assert_eq!(agree(src, "yo\nthere"), "yo!\n");
        let echo = "fn main(input: Lines) -> Lines { input }";
        assert_eq!(agree(echo, "a b\n\nc"), "a b\n\nc\n");
    }

    // A heap too small for the program grows until the program fits, when `--nodes` isn't given.
    #[test]
    fn the_heap_grows_when_nodes_is_not_given() {
        let src = "fn main() -> Vec<Nat, 64> { sort([64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]) }";
        let given = panic::catch_unwind(|| run("t.wf", src, Input::Given(&[]), 2, Some(64)));
        assert!(given.is_err(), "64 nodes should be too few");
        let grown = run_with("t.wf", src, Input::Given(&[]), 2, 64, true).unwrap();
        assert!(grown.result.starts_with("[1, 2, 3,"), "{}", grown.result);
    }
}
