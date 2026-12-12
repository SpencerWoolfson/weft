//! Step 5 of `work/quantities.md` §7: evidence for the conjecture of §4, that in a program the
//! checker accepts no two `DUP`s meet at their principal ports. The corpus is covered by
//! `cargo run -p compiler --example dup_census --release`; these tests cover higher-order programs,
//! and check that the count would see a meeting if there were one.

use runtime::net::Fusion;
use runtime::singlethread::{Heap, boot, reduce};
use runtime::stats::Stats;
use runtime::syntax::load_str;

// Runs a compiled module single-threaded with fusion off, so every meeting is an interaction, and
// returns its result and DUP–DUP meetings.
fn census(module: lang::Module) -> (String, [u64; 2]) {
    let emitted = compiler::compile_module(module).unwrap_or_else(|e| panic!("{e}"));
    let mut program = load_str(&emitted.text()).unwrap_or_else(|e| panic!("{e}"));
    program.book.compile_natives();
    let (mut net, out) = boot(&program.book, program.id("main").unwrap());
    net.fusion = Fusion::NONE;
    let mut stats = Stats::default();
    reduce(&mut net, &program.book, &mut stats);
    (program.readback(&net, net.heap.get(out)), stats.dup_dup)
}

fn checked(src: &str) -> (String, [u64; 2]) {
    census(elaborator::elaborate(src).unwrap_or_else(|e| panic!("{e}")))
}

// A closure that copies its argument, shared by `twice`. The checker rejects it. Compiled without
// the checker, emit's assertion stops it in a debug build; in a release build, where the assertion
// is compiled out, copying the closure copies the `DUP` inside it, and two `DUP`s meet.
const CLOSURE: &str = "
    (def (twice (ω f (-> Nat Nat)) (x Nat)) Nat (f (f x)))
    (def (main) Nat (let (y 1) (twice (fn (x Nat) (+ (+ x x) y)) 3)))
";

#[test]
fn the_count_sees_a_copied_closure() {
    let err = elaborator::elaborate(CLOSURE).unwrap_err().0;
    assert!(err.contains("needs a function pointer"), "{err}");
    // Compile it anyway, as if the checker had passed it: the Nats may be copied, `f` may not.
    let mut module = elaborator::ast::parse(CLOSURE).unwrap();
    for def in &mut module.defs {
        def.shared = vec!["x".to_string(), "y".to_string()];
    }
    if cfg!(debug_assertions) {
        // `AssertUnwindSafe`: nothing is used after the panic, so no half-changed state is seen.
        let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| census(module))).unwrap_err();
        let msg = panic.downcast_ref::<String>().cloned().unwrap_or_default();
        assert!(msg.contains("emit copies `f` in `twice`"), "{msg}");
    } else {
        let (_, [annihilate, commute]) = census(module);
        assert!(annihilate + commute > 0, "copying a closure should make two DUPs meet");
    }
}

#[test]
fn accepted_higher_order_programs_have_none() {
    let programs = [
        // A closed λ that copies its argument, shared by `twice`: lifted into a definition.
        ("(def (twice (ω f (-> Nat Nat)) (x Nat)) Nat (f (f x)))
          (def (main) Nat (twice (fn (x Nat) (+ x x)) 3))", "#12u"),
        // A definition passed as a value, twice over.
        ("(def (twice (ω f (-> Nat Nat)) (x Nat)) Nat (f (f x)))
          (def (add5 (b Nat)) Nat (+ 5 b))
          (def (main) Nat (twice add5 (twice add5 1)))", "#21u"),
        // A shared local pointer, passed on.
        ("(def (twice (ω f (-> Nat Nat)) (x Nat)) Nat (f (f x)))
          (def (sq (x Nat)) Nat (* x x))
          (def (main) Nat (let (ω g sq) (+ (g 2) (twice g 2))))", "#20u"),
        // A closure used once is fine, and is not copied.
        ("(def (main) Nat (let (y 4) ((fn (x Nat) (+ (+ x x) y)) 3)))", "#10u"),
    ];
    for (src, want) in programs {
        assert_eq!(checked(src), (want.to_string(), [0, 0]), "{src}");
    }
    let src = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../programs/higher-order.sexpr")).unwrap();
    assert_eq!(checked(&src), ("#483u".to_string(), [0, 0]));
}
