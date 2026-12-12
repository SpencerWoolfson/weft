//! Ports S-expression programs to the surface syntax: writes `name.wf` beside each `name.sexpr`.
//!
//!   cargo run -p surface --example port -- programs/*.sexpr
//!
//! A file the printer can't port is reported and skipped; the others are still written.

use std::{env, fs, process};

fn main() {
    let paths: Vec<String> = env::args().skip(1).collect();
    if paths.is_empty() {
        eprintln!("usage: port <file.sexpr>…");
        process::exit(2);
    }
    let mut failed = 0;
    for path in &paths {
        let Some(stem) = path.strip_suffix(".sexpr") else {
            eprintln!("{path}: not a .sexpr file");
            failed += 1;
            continue;
        };
        let src = fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}"));
        // `and_then` chains two steps that can each fail: read the sugar tree, then print it.
        match sugar::parse(&src).and_then(|m| surface::print_module(&m, &src)) {
            Ok(text) => fs::write(format!("{stem}.wf"), text).unwrap_or_else(|e| panic!("{stem}.wf: {e}")),
            Err(e) => {
                eprintln!("{path}:{e}");
                failed += 1;
            }
        }
    }
    eprintln!("ported {} of {}", paths.len() - failed, paths.len());
    if failed > 0 {
        process::exit(1);
    }
}
