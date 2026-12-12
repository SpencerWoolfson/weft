//! Finger-tree footprint and cost per operation at each fan-out (node-redesign Q12, designs §6).
//!
//!   cargo run -p compiler --example fingertree_sizes --release
//!
//! A run whose result is a tree leaves only the tree live, so the live nodes at the end are its
//! footprint (plus the result probe). A node is 16 bytes today. Costs per operation are
//! differences of whole runs on the single-threaded runtime:
//!   cons/snoc  = build(n) / n
//!   uncons     = (single(n) - build(n)) / n
//!   nth        = (indexed(n) - concat of two builds) / number of lookups
//!   share      = (shared(n) - single(n)) / n: copying the tree and the second use

use std::fs;
use std::path::PathBuf;

use runtime::net::Rule;
use runtime::singlethread::{boot, reduce, Heap};
use runtime::stats::Stats;
use runtime::syntax::{load_str, Program};

fn compile_sexpr(src: &str) -> Program {
    let (fresh, sexps) = desugar::from_src(src).unwrap_or_else(|e| panic!("{e}"));
    let module = elaborator::elaborate_sexps(src, &sexps, &fresh).unwrap_or_else(|e| panic!("{e}"));
    let emitted = compiler::compile_module(module).unwrap_or_else(|e| panic!("{e}"));
    let mut program = load_str(&emitted.text()).unwrap_or_else(|e| panic!("{e}"));
    program.book.compile_natives();
    program
}

// Runs `base` with a new main; returns (interactions, live nodes at the end).
fn measure(base: &str, ty: &str, body: &str) -> (u64, usize) {
    let (stats, live) = run(base, ty, body);
    (stats.total(), live)
}

fn run(base: &str, ty: &str, body: &str) -> (Stats, usize) {
    let head = base.rsplit_once("(def (main)").unwrap().0;
    let program = compile_sexpr(&format!("{head}(def (main) {ty} {body})\n"));
    let (mut net, _) = boot(&program.book, program.id("main").unwrap());
    let mut stats = Stats::default();
    reduce(&mut net, &program.book, &mut stats);
    (stats, net.heap.live())
}

fn main() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let n = 4000u32;
    let lookups = (2 * n).div_ceil(7) as f64;
    println!("n = {n}; interactions per operation; B/element = tree nodes * 16 / n");
    println!(
        "{:<22} {:>10} {:>10} {:>10} {:>10} {:>10} {:>10}",
        "program", "tree nodes", "B/element", "cons/snoc", "uncons", "nth", "share"
    );
    let files = [
        "fingertree.sexpr",
        "fingertree-k3.sexpr",
        "fingertree-k4.sexpr",
        "fingertree-k5.sexpr",
        "fingertree-k6.sexpr",
        "fingertree-k8.sexpr",
    ];
    for file in files {
        let base = fs::read_to_string(root.join("programs").join(file)).unwrap();
        let (build, tree) = measure(&base, "Tree", &format!("(build {n} 7 Empty)"));
        let (both, _) = measure(&base, "Tree", &format!("(concat (build {n} 7 Empty) (build {n} 11 Empty))"));
        let (single, _) = measure(&base, "Nat", &format!("(single {n})"));
        let (indexed, _) = measure(&base, "Nat", &format!("(indexed {n})"));
        let (shared, _) = measure(&base, "Nat", &format!("(shared {n})"));
        let per = |x: u64| x as f64 / n as f64;
        println!(
            "{file:<22} {tree:>10} {:>10.1} {:>10.1} {:>10.1} {:>10.1} {:>10.1}",
            tree as f64 * 16.0 / n as f64,
            per(build),
            per(single - build),
            (indexed - both) as f64 / lookups,
            per(shared - single),
        );
    }

    // Where a lookup's interactions go, by rule (fused annihilations are not counted).
    println!("\nnth by rule (interactions per lookup)");
    print!("{:<22}", "program");
    for rule in Rule::ALL {
        print!(" {:>10}", format!("{rule:?}"));
    }
    println!();
    for file in files {
        let base = fs::read_to_string(root.join("programs").join(file)).unwrap();
        let (both, _) = run(&base, "Tree", &format!("(concat (build {n} 7 Empty) (build {n} 11 Empty))"));
        let (indexed, _) = run(&base, "Nat", &format!("(indexed {n})"));
        print!("{file:<22}");
        for rule in Rule::ALL {
            let d = indexed.count(rule) as f64 - both.count(rule) as f64;
            print!(" {:>10.1}", d / lookups);
        }
        println!();
    }
}
