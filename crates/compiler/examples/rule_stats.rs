//! Interactions per rule and fusion counts for programs/*.sexpr, single-threaded.
//!
//!   cargo run -p compiler --example rule_stats --release [names…]
//!
//! With no names, every program. Used to compare encodings (constructor-labels step 5).

use std::fs;
use std::path::PathBuf;

use runtime::singlethread::{Heap, boot, reduce};
use runtime::stats::Stats;
use runtime::syntax::load_str;

fn main() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../programs");
    let mut names: Vec<String> = std::env::args().skip(1).collect();
    if names.is_empty() {
        names = fs::read_dir(&root)
            .unwrap()
            .filter_map(|e| e.ok()?.file_name().into_string().ok())
            .filter_map(|n| n.strip_suffix(".sexpr").map(String::from))
            .collect();
        names.sort();
    }
    for name in names {
        let src = fs::read_to_string(root.join(format!("{name}.sexpr"))).unwrap();
        let (fresh, sexps) = desugar::from_src(&src).unwrap_or_else(|e| panic!("{e}"));
        let module = elaborator::elaborate_sexps(&src, &sexps, &fresh).unwrap_or_else(|e| panic!("{e}"));
        let emitted = compiler::compile_module(module).unwrap_or_else(|e| panic!("{e}"));
        let mut program = load_str(&emitted.text()).unwrap_or_else(|e| panic!("{e}"));
        program.book.compile_natives();
        let (mut net, out) = boot(&program.book, program.id("main").unwrap());
        let mut stats = Stats::default();
        reduce(&mut net, &program.book, &mut stats);
        let result = program.readback(&net, net.heap.get(out));
        println!("== {name} = {result}");
        print!("{stats}");
        println!("fused {:?}", net.fused);
    }
}
