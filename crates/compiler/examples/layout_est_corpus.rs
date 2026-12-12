//! Static layout estimates for node-layout Phase 2 prep (templates only; no rule changes).
//!
//!   cargo run -p compiler --example layout_est_corpus --release

use std::fs;
use std::path::PathBuf;

use runtime::layout_est::LayoutEst;
use runtime::syntax::{load_str, Program};

fn strip_comments(src: &str) -> String {
    src.lines()
        .filter(|l| !l.trim_start().starts_with(';'))
        .collect::<Vec<_>>()
        .join("\n")
}

fn compile_sexpr(src: &str) -> Program {
    let (fresh, sexps) = desugar::from_src(src).unwrap_or_else(|e| panic!("{e}"));
    let module = elaborator::elaborate_sexps(src, &sexps, &fresh).unwrap_or_else(|e| panic!("{e}"));
    let emitted = compiler::compile_module(module).unwrap_or_else(|e| panic!("{e}"));
    let mut program = load_str(&emitted.text()).unwrap_or_else(|e| panic!("{e}"));
    program.book.compile_natives();
    program
}

fn load_ic(path: &str) -> Program {
    let src = fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}"));
    let mut program = load_str(&src).unwrap_or_else(|e| panic!("{path}: {e}"));
    program.book.compile_natives();
    program
}

fn est_program(label: &str, program: &Program, combined: &mut LayoutEst) {
    let mut e = LayoutEst::default();
    e.observe_book(&program.book);
    eprintln!("=== {label} ===\n{e}");
    combined.absorb(&e);
}

fn main() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut combined = LayoutEst::default();

    for name in ["fib", "bep", "bs", "sieve", "msort", "alphabeta"] {
        let path = root.join(format!("crates/runtime/programs/{name}.ic"));
        est_program(name, &load_ic(path.to_str().unwrap()), &mut combined);
    }

    for name in [
        "collatz",
        "nqueens",
        "sudoku",
        "sort8",
        "mandelbrot",
        "histogram",
        "tictactoe",
        "gcd",
        "maze",
        "bytecode",
        "rle",
        "negamax",
    ] {
        let path = root.join(format!("programs/{name}.sexpr"));
        let src = strip_comments(
            &fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display())),
        );
        est_program(name, &compile_sexpr(&src), &mut combined);
    }

    eprintln!("=== COMBINED (static templates) ===\n{combined}");
}
