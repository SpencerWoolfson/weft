//! `DUP`–`DUP` census, step 5 of `work/quantities.md` §7.
//!
//!   cargo run -p compiler --example dup_census --release [names…]
//!
//! For every program in `programs/` (or the ones named), runs the net single-threaded with fusion
//! off, so that every meeting of two nodes is an interaction, and counts the `DUP`s that meet at
//! their principal ports (`runtime::stats::Stats::dup_dup`). The conjecture of §4 is that a program
//! the checker accepts has none: with closures never copied, fixed `DUP` levels can't mis-pair.

use std::fs;
use std::path::PathBuf;

use runtime::net::Fusion;
use runtime::singlethread::{boot, reduce};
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
    let (mut programs, mut meetings) = (0, 0);
    for name in names {
        let src = fs::read_to_string(root.join(format!("{name}.sexpr"))).unwrap();
        let (fresh, sexps) = desugar::from_src(&src).unwrap_or_else(|e| panic!("{name}: {e}"));
        let module = elaborator::elaborate_sexps(&src, &sexps, &fresh).unwrap_or_else(|e| panic!("{name}: {e}"));
        let emitted = compiler::compile_module(module).unwrap_or_else(|e| panic!("{name}: {e}"));
        let mut program = load_str(&emitted.text()).unwrap_or_else(|e| panic!("{name}: {e}"));
        program.book.compile_natives();
        let (mut net, _) = boot(&program.book, program.id("main").unwrap());
        net.fusion = Fusion::NONE;
        let mut stats = Stats::default();
        reduce(&mut net, &program.book, &mut stats);
        let [annihilate, commute] = stats.dup_dup;
        println!("{name:<20} {:>12} interactions   dup-dup: {annihilate} annihilate, {commute} commute", stats.total());
        programs += 1;
        meetings += annihilate + commute;
    }
    println!();
    println!("{programs} programs, {meetings} DUP–DUP meetings");
}
