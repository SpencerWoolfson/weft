//! Binding-shape census for straight-line-calls step 2 (`plans/straight-line-calls.md`).
//!
//!   cargo run -p compiler --example shape_census --release [extra.sexpr …]
//!
//! For every definition in the corpus: how many nodes its root pattern has, and how many binding
//! shapes a fused call can produce. A shape is the set of pattern nodes that fuse; it holds the root
//! and the parent of every node in it, so for a pattern tree the count is
//! `shapes(n) = product over children c of (1 + shapes(c))`.

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use runtime::native::NativeDef;
use runtime::syntax::{Program, load_str};

fn strip_comments(src: &str) -> String {
    src.lines().filter(|l| !l.trim_start().starts_with(';')).collect::<Vec<_>>().join("\n")
}

fn compile_sexpr(src: &str) -> Result<Program, String> {
    let (fresh, sexps) = desugar::from_src(src).map_err(|e| e.to_string())?;
    let module = elaborator::elaborate_sexps(src, &sexps, &fresh).map_err(|e| e.to_string())?;
    let emitted = compiler::compile_module(module).map_err(|e| e.to_string())?;
    let mut program = load_str(&emitted.text()).map_err(|e| e.to_string())?;
    program.book.compile_natives();
    Ok(program)
}

fn shapes(native: &NativeDef, i: usize) -> u64 {
    native.pattern[i].children.iter().flatten().map(|&c| 1 + shapes(native, c)).product()
}

fn main() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut programs: Vec<(String, Program)> = Vec::new();
    for name in ["fib", "bep", "bs", "sieve", "msort", "alphabeta"] {
        let src = fs::read_to_string(root.join(format!("crates/runtime/programs/{name}.ic"))).unwrap();
        let mut program = load_str(&src).unwrap();
        program.book.compile_natives();
        programs.push((name.to_string(), program));
    }
    let mut paths: Vec<_> = fs::read_dir(root.join("programs")).unwrap().flatten().map(|e| e.path()).collect();
    paths.sort();
    paths.extend(std::env::args().skip(1).map(PathBuf::from));
    for path in paths {
        let name = path.file_stem().unwrap().to_string_lossy().to_string();
        let src = strip_comments(&fs::read_to_string(&path).unwrap());
        match compile_sexpr(&src) {
            Ok(p) => programs.push((name, p)),
            Err(e) => eprintln!("skip {name}: {}", e.lines().next().unwrap_or("")),
        }
    }
    // (pattern nodes, shapes) → number of definitions
    let mut table: BTreeMap<(usize, u64), usize> = BTreeMap::new();
    let (mut defs, mut max_nodes, mut max_shapes) = (0, 0, 0);
    for (name, program) in &programs {
        for (id, native) in program.book.native.iter().enumerate() {
            defs += 1;
            let n = native.pattern.len();
            let s = if n == 0 { 0 } else { shapes(native, 0) };
            *table.entry((n, s)).or_default() += 1;
            if n > max_nodes || s > max_shapes {
                println!("new max: {name} {} — {n} pattern nodes, {s} shapes", program.names[id]);
            }
            if n > runtime::native::MAX_PATTERN {
                println!(
                    "over the cap: {name} {} — {n} pattern nodes, {s} shapes, fuses {}",
                    program.names[id], native.fuse_limit
                );
            }
            max_nodes = max_nodes.max(n);
            max_shapes = max_shapes.max(s);
        }
    }
    println!("\n{} programs, {defs} definitions", programs.len());
    println!("pattern nodes  shapes  definitions");
    for ((n, s), count) in table {
        println!("{n:>13}  {s:>6}  {count:>11}");
    }
    println!("max pattern nodes {max_nodes}, max shapes {max_shapes}");
}
