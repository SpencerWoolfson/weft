//! Bit census over the IPS corpus `.ic` files and a slice of `programs/*.sexpr`.
//!
//!   cargo run -p compiler --example census_corpus --release
//!
//! Prints one block per program, then a combined census. Node-layout Phase 0.

use std::fs;
use std::path::PathBuf;

use runtime::census::Census;
use runtime::singlethread::{boot, reduce};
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

fn census_program(label: &str, program: &Program, combined: &mut Census) {
    let main = program.id("main").unwrap_or_else(|| panic!("{label}: no @main"));
    let (mut net, _) = boot(&program.book, main);
    let mut c = Census::default();
    c.observe_book(&program.book);
    reduce(&mut net, &program.book, &mut c);
    eprintln!("=== {label} ===\n{c}\n");
    combined.absorb(&c);
}

fn main() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut combined = Census::default();

    let ic_names = ["fib", "bep", "bs", "sieve", "msort", "alphabeta"];
    for name in ic_names {
        let path = root.join(format!("crates/runtime/programs/{name}.ic"));
        let program = load_ic(path.to_str().unwrap());
        census_program(name, &program, &mut combined);
    }

    let sexpr_names = [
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
    ];
    for name in sexpr_names {
        let path = root.join(format!("programs/{name}.sexpr"));
        let src = strip_comments(
            &fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display())),
        );
        let program = compile_sexpr(&src);
        census_program(name, &program, &mut combined);
    }

    eprintln!("=== COMBINED (all above) ===\n{combined}");
}
