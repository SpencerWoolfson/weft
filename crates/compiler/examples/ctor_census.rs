//! Constructor census (constructor-labels step 1): how many constructors of each field count every
//! program builds and matches, and what constructor labels would save.
//!
//!   cargo run -p compiler --example ctor_census --release
//!
//! The net can't tell a constructor cell `CON(#tag, payload)` from a pair whose first element is a
//! Nat, so constructors are counted in the reference evaluator (`eval::run_counting`), which builds
//! and matches them explicitly. Matches are cross-checked in the net: a constructor match is a `SWI`
//! on an exact table meeting a constructor node or, for a constructor without fields, a `U32` (an `if`
//! uses `Bool`, and a match on a Nat has a default).
//! Nodes born come from the slot census (template nodes × expansions, an upper bound).

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use elaborator::eval;
use runtime::net::{Book, Kind, Port, TableRef, Tag, Tracer};
use runtime::singlethread::{boot, reduce};
use runtime::slot_census::SlotCensus;
use runtime::syntax::{load_str, Program};

// Counts constructor matches in the net: a SWI on an exact table meeting a constructor node or a U32.
struct Matches<'b> {
    book: &'b Book,
    exact_u32: u64,
    interactions: u64,
}

impl Tracer for Matches<'_> {
    fn interaction(&mut self, a: Port, b: Port) {
        self.interactions += 1;
        // A constructor with fields arrives as a constructor node, one without as its tag.
        let (swi, other) = match (a.tag(), b.tag()) {
            (Tag::Swi, Tag::Val | Tag::Comb) => (a, b),
            (Tag::Val | Tag::Comb, Tag::Swi) => (b, a),
            _ => return,
        };
        let table = &self.book.tables[TableRef::from_ext(swi.ext()).table as usize];
        let is_ctor_match = if other.tag() == Tag::Val { other.value().kind == Kind::U32 } else { other.is_ctor() };
        if table.exact && is_ctor_match {
            self.exact_u32 += 1;
        }
    }
}

fn compile(src: &str) -> (Program, lang::Module) {
    let (fresh, sexps) = desugar::from_src(src).unwrap_or_else(|e| panic!("{e}"));
    let module = elaborator::elaborate_sexps(src, &sexps, &fresh).unwrap_or_else(|e| panic!("{e}"));
    let emitted = compiler::compile_module(module.clone()).unwrap_or_else(|e| panic!("{e}"));
    let mut program = load_str(&emitted.text()).unwrap_or_else(|e| panic!("{e}"));
    program.book.compile_natives();
    (program, module)
}

// Nodes a constructor with k fields takes today, and under constructor labels (proposal §3.4).
fn nodes_today(k: usize) -> u64 {
    k.max(1) as u64
}
fn nodes_labelled(k: usize) -> u64 {
    match k {
        0 => 0,
        1 => 1,
        k => k as u64 - 1,
    }
}

fn bucket(k: usize) -> usize {
    k.min(3)
}

fn main() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../programs");
    let mut names: Vec<String> = fs::read_dir(&root)
        .unwrap()
        .filter_map(|e| e.ok()?.file_name().into_string().ok())
        .filter(|n| n.ends_with(".sexpr"))
        .collect();
    names.sort();

    println!("Nodes: constructor nodes built today, nodes born (upper bound), and nodes saved by labels (§3.4)");
    println!("counted over max(built, matched) per field count: every match consumes a constructor cell, and");
    println!("cells that DUPs copy are matched without the evaluator ever building them.");
    println!("Interactions: total, and the one saved per match (a lower bound: proposal §3.3).");
    println!(
        "{:<18} {:>8} {:>8} {:>8} {:>8} {:>8} {:>8} {:>9} {:>9} {:>8} {:>6} {:>10} {:>6}",
        "program", "built 0", "built 1", "built 2", "built≥3", "matched", "net", "ctor nod", "born", "saved", "%", "inter", "%"
    );
    let mut all_built = BTreeMap::<usize, u64>::new();
    let (mut all_matched, mut all_net, mut all_today, mut all_saved, mut all_born, mut all_inter) = (0, 0, 0, 0, 0, 0);
    for name in names {
        let src = fs::read_to_string(root.join(&name)).unwrap();
        let (program, module) = compile(&src);
        let (result, counts) = eval::run_counting(&src, &module);
        result.unwrap_or_else(|e| panic!("{name}: {e}"));

        let main = program.id("main").unwrap();
        let (mut net, _) = boot(&program.book, main);
        let mut m = Matches { book: &program.book, exact_u32: 0, interactions: 0 };
        reduce(&mut net, &program.book, &mut m);
        let (mut net2, _) = boot(&program.book, main);
        let mut census = SlotCensus::default();
        census.run(&mut net2, &program.book, main);

        let mut b = [0u64; 4];
        let mut today = 0;
        for (&k, &n) in &counts.built {
            b[bucket(k)] += n;
            today += n * nodes_today(k);
            *all_built.entry(k).or_default() += n;
        }
        // Cells per field count: at least those built, and at least those matched.
        let mut saved = 0;
        for k in counts.built.keys().chain(counts.matched.keys()).copied().collect::<std::collections::BTreeSet<_>>() {
            let cells = counts.built.get(&k).copied().unwrap_or(0).max(counts.matched.get(&k).copied().unwrap_or(0));
            saved += cells * (nodes_today(k) - nodes_labelled(k));
        }
        let matched: u64 = counts.matched.values().sum();
        let born = census.nodes_born();
        if today == 0 {
            continue; // builds no constructors: nothing to save
        }
        println!(
            "{:<18} {:>8} {:>8} {:>8} {:>8} {:>8} {:>8} {:>9} {:>9} {:>8} {:>5.1}% {:>10} {:>5.1}%",
            name.trim_end_matches(".sexpr"), b[0], b[1], b[2], b[3], matched, m.exact_u32, today, born, saved,
            100.0 * saved as f64 / born as f64,
            m.interactions,
            100.0 * matched as f64 / m.interactions as f64
        );
        all_inter += m.interactions;
        all_matched += matched;
        all_net += m.exact_u32;
        all_today += today;
        all_saved += saved;
        all_born += born;
    }
    println!();
    println!("constructors built, by field count: {all_built:?}");
    println!(
        "programs that build constructors: matched {all_matched} (net {all_net}); constructor nodes today \
         {all_today}; saved {all_saved} of {all_born} nodes born ({:.1}%); at least {all_matched} of \
         {all_inter} interactions ({:.1}%)",
        100.0 * all_saved as f64 / all_born as f64,
        100.0 * all_matched as f64 / all_inter as f64
    );
}
