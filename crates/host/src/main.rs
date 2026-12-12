//! The `weft` command: run a program against the console, `.wf` in the surface syntax or `.sexpr`
//! in S-expressions. `weft help` lists the commands.
//!
//!   weft run program.wf [input…]   (or `weft program.wf [input…]`)
//!
//! Runs `main` on every core (`host::threads`): the multithreaded runtime, on a heap that grows
//! as needed, or the single-threaded runtime, the reference, with `--threads 1`. Each input file
//! after the program goes to one of `main`'s parameters, in order, and `-` is stdin; with no files,
//! a `main` with one parameter reads stdin. A `Stream` parameter is whitespace-separated Nats, and
//! a `Lines` parameter is one string per line. A `Stream` result prints one Nat per line, a `Lines` result the text of each line, and
//! any other result as Weft writes it (`host::show`). `--time` adds the interactions and the time.
//!
//!   weft trace FILE program.wf
//!
//! Writes the run, round by round, to `FILE` as JSON (`host::trace`, `runtime::trace`), and prints
//! the result, with the number of rounds and interactions on stderr.
//!
//!   weft emit-rs DIR program.sexpr
//!
//! Writes a standalone Rust crate at `DIR` that runs the program with generated straight-line code
//! (`host::emit`, `plans/straight-line-calls.md` step 7) instead of running it here.
//!
//! The binary was called `host` until 2026-11-30; the old flag forms (`--threads`, `--trace`,
//! `--emit-rs` first) still work. `cargo run -p host -- …` runs it from the repository.

use std::env;
use std::fs;
use std::panic;
use std::process;
use std::thread;

use host::console::Input;
use host::{emit, threads, trace};

fn main() {
    // A panic is reported once, as an error message, by `report` below, not by Rust's default
    // "thread 'main' panicked at …" text. With RUST_BACKTRACE set, Rust's own report stays, for
    // debugging Weft itself.
    if env::var_os("RUST_BACKTRACE").is_none() {
        panic::set_hook(Box::new(|_| {}));
    }
    // The whole run happens on one large stack (`sexp::with_stack`): deeply nested programs, such
    // as a large `sort`, recurse deeper than a thread's stack allows.
    if let Err(payload) = panic::catch_unwind(|| elaborator::sexp::with_stack(run)) {
        report(&*payload);
        process::exit(1);
    }
}

// Errors a program can cause at run time, as the runtime words them. Any other panic is a bug in
// Weft: an ill-typed redex, an unknown op.
const PROGRAM_ERRORS: [&str; 6] =
    ["overflow", "division by zero", "get out of bounds", "set out of bounds", "pop on empty", "out of nodes"];

fn report(payload: &(dyn std::any::Any + Send)) {
    let message = threads::panic_message(payload).unwrap_or("a panic with no message");
    if PROGRAM_ERRORS.iter().any(|e| message.starts_with(e)) {
        eprintln!("error: {message}");
    } else {
        eprintln!("internal error: {message}");
        eprintln!("This is a bug in Weft, not in your program. RUST_BACKTRACE=1 shows where it happened.");
    }
}

fn run() {
    let args: Vec<String> = env::args().skip(1).collect();
    let Some(first) = args.first() else {
        help();
        process::exit(1);
    };
    let rest = &args[1..];
    match first.as_str() {
        "help" | "--help" | "-h" => help(),
        "version" | "--version" | "-V" => println!("weft {}", env!("CARGO_PKG_VERSION")),
        "run" => run_program(rest),
        "trace" | "--trace" => run_trace(rest),
        "emit-rs" | "--emit-rs" => run_emit(rest),
        // `weft program.wf` and the old `host --threads N program.wf` both mean `run`.
        _ => run_program(&args),
    }
}

// `run [--threads N] [--nodes M] [--time] FILE [INPUT…]`: options anywhere, then the program, then
// one input file per parameter of `main`, `-` for stdin.
fn run_program(args: &[String]) {
    let mut threads = None;
    let mut nodes = None;
    let mut time = false;
    let mut header = true;
    let mut path = None;
    let mut inputs = Vec::new();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        let mut number = |flag: &str| -> usize {
            args.next()
                .and_then(|v| v.parse().ok())
                .filter(|&n| n > 0)
                .unwrap_or_else(|| usage(&format!("{flag} needs a whole number above 0")))
        };
        match arg.as_str() {
            "--threads" => threads = Some(number("--threads")),
            "--nodes" => nodes = Some(number("--nodes")),
            "--time" => time = true,
            "--no-header" => header = false,
            flag if flag.starts_with('-') && flag != "-" => usage(&format!("unknown option `{flag}`")),
            file if path.is_none() => path = Some(file.to_string()),
            input => inputs.push(input.to_string()),
        }
    }
    let Some(path) = path else {
        usage("which program? give a .wf or .sexpr file");
    };
    let threads = threads.unwrap_or_else(every_core);
    let src = read_file(&path);
    match threads::run(&path, &src, Input::Files { files: &inputs, header }, threads, nodes) {
        Ok(t) => {
            print!("{}", t.result);
            if time {
                let s = if threads == 1 { "" } else { "s" };
                eprintln!("{} interactions in {:.2?} on {threads} thread{s}", t.interactions, t.elapsed);
            }
        }
        Err(e) => {
            eprintln!("{e}");
            process::exit(1);
        }
    }
}

// The number of cores this machine offers, or 1 if it won't say.
fn every_core() -> usize {
    thread::available_parallelism().map_or(1, |n| n.get())
}

fn run_trace(args: &[String]) {
    let [file, path] = args else {
        usage("trace takes an output file and a program: weft trace out.json program.wf");
    };
    let src = read_file(path);
    match trace::trace(path, &src) {
        Ok(t) => {
            fs::write(file, t.to_json()).unwrap_or_else(|e| {
                eprintln!("{file}: {e}");
                process::exit(1);
            });
            // The trace keeps the runtime's raw readback, which the drawings in viz/ use. For the
            // screen, run the program once more and print the result as Weft writes it; traced
            // programs are small, so the second run costs little.
            match threads::run(path, &src, Input::Given(&[]), 1, None) {
                Ok(run) => print!("{}", run.result),
                Err(_) => println!("{}", t.result),
            }
            eprintln!("{} rounds, {} interactions, written to {file}", t.rounds.len(), t.interactions);
        }
        Err(e) => {
            eprintln!("{e}");
            process::exit(1);
        }
    }
}

fn run_emit(args: &[String]) {
    let [dir, path] = args else {
        usage("emit-rs takes a directory and a program: weft emit-rs out/ program.sexpr");
    };
    if let Err(e) = emit::emit_rs(path, dir) {
        eprintln!("{e}");
        process::exit(1);
    }
}

fn read_file(path: &str) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("{path}: {e}");
        process::exit(1);
    })
}

fn help() {
    println!(
        "weft {}: run Weft programs on every core

usage:
  weft run [options] <file> [input…]
                                run a program; `weft <file>` does the same
  weft trace <out.json> <file>  record the run round by round, for the drawings in viz/
  weft emit-rs <dir> <file>     write a Rust crate that runs the program as generated code
  weft help                     show this message
  weft version                  show the version

options for run:
  --threads <n>   how many threads to run on (default: every core, {} here)
  --nodes <m>     the heap, in nodes, when running on more than one thread
                  (default: starts at {} and grows as needed)
  --time          print the number of interactions and the time on stderr
  --no-header     read every row of a CSV input file as data (by default the first row is a
                  header and is skipped)

<file> is a .wf program, or .sexpr in the S-expression core. Each input file goes to one of
main's parameters, in order, and `-` is stdin. A .csv or .json file is read at the parameter's
type: numbers, strings, tuples, vectors, lists and records. Other text fills a Stream (its
words) or Lines (its lines). With no input files, a main with one parameter reads stdin;
otherwise stdin is not read.",
        env!("CARGO_PKG_VERSION"),
        every_core(),
        threads::DEFAULT_NODES,
    );
}

fn usage(problem: &str) -> ! {
    eprintln!("weft: {problem}");
    eprintln!("Run `weft help` to see the commands.");
    process::exit(1);
}
