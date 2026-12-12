//! High-level programs on trees and search: minimax / alpha-beta, N-queens, an expression evaluator.
mod common;
use common::run;
use std::fs;

fn load(name: &str) -> String {
    let path = format!("{}/../../programs/{name}", env!("CARGO_MANIFEST_DIR"));
    fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("{path}: {e}"))
        .lines()
        .filter(|l| !l.trim_start().starts_with(';'))
        .collect::<Vec<_>>()
        .join("\n")
}

fn with_main(src: &str, main: &str) -> String {
    let head = src.rsplit_once("(def (main)").unwrap().0;
    format!("{head}(def (main) Nat {main})\n")
}

#[test]
fn minimax_and_alphabeta_same_answer() {
    let base_mm = load("minimax.sexpr");
    let base_ab = load("alphabeta.sexpr");

    for depth in [3u32, 4, 5, 6] {
        let mm = run(&with_main(
            &base_mm,
            &format!("(mmMax (build {depth} 1))"),
        ));
        let ab = run(&with_main(
            &base_ab,
            &format!("(abMax {depth} 1 0 255)"),
        ));
        assert_eq!(mm.result, ab.result, "depth {depth}");
        println!(
            "depth {depth}: minimax {}  alphabeta {}  result {}  ab/mm={:.2}",
            mm.interactions,
            ab.interactions,
            mm.result,
            ab.interactions as f64 / mm.interactions as f64
        );
    }

    let moves = run(&load("alphabeta-moves.sexpr"));
    println!(
        "alphabeta-moves: {} interactions, result {}",
        moves.interactions, moves.result
    );
}

// N-queens: known solution counts for n = 1 to 8 (OEIS A000170).
#[test]
fn nqueens_counts_solutions() {
    let list = load("nqueens-list.sexpr");
    let bit = load("nqueens.sexpr");
    for (n, solutions) in [(1u32, 1u32), (2, 0), (3, 0), (4, 2), (5, 10), (6, 4), (7, 40), (8, 92)] {
        let main = format!("(queens {n})");
        let r_list = run(&with_main(&list, &main));
        let r_bit = run(&with_main(&bit, &main));
        assert_eq!(r_list.result, format!("#{solutions}u"), "list n = {n}");
        assert_eq!(r_bit.result, format!("#{solutions}u"), "bitmask n = {n}");
        assert_eq!(
            r_list.result, r_bit.result,
            "list and bitmask disagree at n = {n}"
        );
        println!(
            "nqueens n={n}: list {}  bitmask {}  solutions {solutions}",
            r_list.interactions, r_bit.interactions
        );
    }
}

// expr.sexpr's build and eval, in Rust. A tree is never built: each node is evaluated as it is
// generated, which gives the same value.
fn expr_expected(depth: u32, seed: u32) -> u32 {
    if depth == 0 {
        return seed % 10;
    }
    let l = expr_expected(depth - 1, (seed * 31 + 7) % 1000);
    let r = expr_expected(depth - 1, (seed * 17 + 3) % 1000);
    if seed.is_multiple_of(2) { (l + r) % 1000 } else { (l * r) % 1000 }
}

#[test]
fn expr_evaluates() {
    let base = load("expr.sexpr");
    for depth in [0u32, 1, 2, 4, 6, 8] {
        let r = run(&with_main(&base, &format!("(eval (build {depth} 1))")));
        assert_eq!(r.result, format!("#{}u", expr_expected(depth, 1)), "depth {depth}");
        println!("expr depth={depth}: {} interactions", r.interactions);
    }
}

/// Strict `foldl` vs `match`+`if` early exit (`programs/fold-early-exit.sexpr`, A3).
#[test]
fn fold_early_exit_vs_strict_foldl() {
    let base = load("fold-early-exit.sexpr");
    let strict = run(&with_main(&base, "(foldl add-bump 0 (upto 8 1))"));
    let early = run(&with_main(&base, "(fold-early (upto 8 1) 0)"));
    assert_eq!(early.result, "#24u", "stops at third bump");
    assert_eq!(strict.result, "#124u", "full list sum");
    println!(
        "fold early-exit: strict {}  early {}  ratio {:.3}",
        strict.interactions,
        early.interactions,
        early.interactions as f64 / strict.interactions as f64
    );
    assert!(
        early.interactions < strict.interactions,
        "pruned tail should cost less than strict foldl"
    );
    compile_check(&base);
}

/// Build-first vs demand-driven alpha-beta: same answers; demand-driven should use fewer interactions.
#[test]
fn alphabeta_demand_driven_vs_build_first() {
    let demand = load("alphabeta.sexpr");
    let build_first = load("alphabeta-build.sexpr");

    for depth in [3u32, 4, 5, 6] {
        let d = run(&with_main(&demand, &format!("(abMax {depth} 1 0 255)")));
        let b = run(&with_main(
            &build_first,
            &format!("(abMax (build {depth} 1) 0 255)"),
        ));
        assert_eq!(d.result, b.result, "depth {depth}");
        println!(
            "depth {depth}: build-first {}  demand {}  ratio {:.3}",
            b.interactions,
            d.interactions,
            d.interactions as f64 / b.interactions as f64
        );
        assert!(
            d.interactions <= b.interactions,
            "demand-driven should not exceed build-first at depth {depth}"
        );
    }

    // Deeper ladder: interaction-only (beta 255 is below some leaf values at depth 8).
    let d8 = run(&with_main(&demand, "(abMax 8 1 0 255)"));
    let b8 = run(&with_main(&build_first, "(abMax (build 8 1) 0 255)"));
    assert_eq!(d8.result, b8.result, "depth 8 same wrong ceiling");
    println!(
        "depth 8 (beta 255): build-first {}  demand {}  ratio {:.3}",
        b8.interactions,
        d8.interactions,
        d8.interactions as f64 / b8.interactions as f64
    );
}

/// G28 ladder: depth × branching 2; demand AB matches demand MM on the same (depth, pos).
#[test]
fn g28_ladder_mm_ab_agree() {
    let base = load("g28-ladder.sexpr");
    for depth in [3u32, 4, 5, 6] {
        let mm = run(&with_main(&base, &format!("(mmMax {depth} 1)")));
        let ab = run(&with_main(&base, &format!("(abMax {depth} 1 0 255)")));
        assert_eq!(mm.result, ab.result, "depth {depth}");
        println!(
            "g28 depth {depth}: mm {}  ab {}  ab/mm={:.3}",
            mm.interactions,
            ab.interactions,
            ab.interactions as f64 / mm.interactions as f64
        );
    }
}

/// G8 tic-tac-toe: W32 bitmasks, demand minimax / alpha-beta. Score 2 = X, 1 = draw, 0 = O.
#[test]
fn tictactoe_perfect_play() {
    let base = load("tictactoe.sexpr");
    compile_check(&base);

    let empty_src = with_main(&base, "(mmMax 0w 0w)");
    let module = elaborate(&empty_src).unwrap_or_else(|e| panic!("{e}"));
    let draw = elaborator::eval::run(&empty_src, &module).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(draw.to_string(), "#1u", "empty board is a draw (evaluator)");

    let mid = run(&with_main(&base, "(mmMax (sqbit 0) (sqbit 4))"));
    assert_eq!(mid.result, "#1u", "corner+center is still a draw");
    let ab_mid = run(&with_main(&base, "(abMax (sqbit 0) (sqbit 4) 0 3)"));
    assert_eq!(ab_mid.result, mid.result, "alpha-beta matches minimax");
    println!(
        "tictactoe mid: mm {}  ab {}  ab/mm={:.3}",
        mid.interactions,
        ab_mid.interactions,
        ab_mid.interactions as f64 / mid.interactions as f64
    );
}

/// G13 Shidoku: W32 row/col/box digit masks + backtrack; fixed puzzle has one solution.
#[test]
fn sudoku_shidoku_unique() {
    let base = load("sudoku.sexpr");
    compile_check(&base);

    let module = elaborate(&base).unwrap_or_else(|e| panic!("{e}"));
    let solutions = elaborator::eval::run(&base, &module).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(solutions.to_string(), "#1u", "unique solution (evaluator)");

    let net = run(&with_main(
        &base,
        "(solve-from 0 18465w 33345w 33825w 10305w)",
    ));
    assert_eq!(net.result, "#1u", "unique solution (net)");
    assert_eq!(net.result, solutions.to_string(), "evaluator and net agree");
    println!(
        "shidoku: {} interactions, peak live {}",
        net.interactions, net.live
    );
}

/// Full empty-board search on the net (above the default 50M interaction test budget).
#[test]
#[ignore = "release: cargo test -p compiler tictactoe_empty_net --release -- --ignored --nocapture"]
fn tictactoe_empty_net() {
    let base = load("tictactoe.sexpr");
    const BUDGET: u64 = 120_000_000;
    let mm = common::run_budgeted(&with_main(&base, "(mmMax 0w 0w)"), BUDGET);
    assert_eq!(mm.result, "#1u", "empty board is a draw (net)");
    let ab = common::run_budgeted(&with_main(&base, "(abMax 0w 0w 0 3)"), BUDGET);
    assert_eq!(ab.result, mm.result, "alpha-beta agrees on draw");
    println!(
        "tictactoe empty: mm {}  ab {}  peak {}  ab/mm={:.3}",
        mm.interactions,
        ab.interactions,
        mm.live,
        ab.interactions as f64 / mm.interactions as f64
    );
}

#[test]
fn bitkit_smoke() {
    let run = run(&load("bitkit.sexpr"));
    assert_eq!(run.result, "#116u", "kit-smoke oracle");
}

/// G4: one `ab` with a `maxing` flag matches separate `abMax` / `abMin`.
#[test]
fn negamax_matches_alphabeta() {
    let nm = load("negamax.sexpr");
    let ab = load("alphabeta.sexpr");
    for depth in [3u32, 4, 5, 6] {
        let a = run(&with_main(&ab, &format!("(abMax {depth} 1 0 255)")));
        let n = run(&with_main(
            &nm,
            &format!("(ab true {depth} 1 0 255)"),
        ));
        assert_eq!(n.result, a.result, "depth {depth}");
        println!(
            "negamax depth {depth}: ab {}  nm {}  result {}",
            a.interactions, n.interactions, a.result
        );
    }
}

/// G15: 4×4 bitmask maze; shortest path 0→15 with walls at 5 and 10 is 6.
#[test]
fn maze_shortest_path() {
    let r = run(&load("maze.sexpr"));
    assert_eq!(r.result, "#6u");
    println!(
        "maze 4x4: {} interactions, peak live {}",
        r.interactions, r.live
    );
}

fn elaborate(src: &str) -> Result<lang::Module, elaborator::sexp::Error> {
    let (fresh, sexps) = desugar::from_src(src)?;
    elaborator::elaborate_sexps(src, &sexps, &fresh)
}

fn compile_check(src: &str) {
    let (fresh, sexps) = desugar::from_src(src).expect("desugar");
    let module = elaborator::elaborate_sexps("tictactoe", &sexps, &fresh).expect("elaborate");
    compiler::compile_module(module).expect("compile");
}

#[test]
fn tree_adt_checks() {
    fn compile(src: &str) -> Result<compiler::Emitted, elaborator::sexp::Error> {
        let (fresh, sexps) = desugar::from_src(src)?;
        let module = elaborator::elaborate_sexps(src, &sexps, &fresh)?;
        compiler::compile_module(module).map_err(|e| elaborator::sexp::Error(e.0))
    }
    // Tree ADT compiles (minimax, build-first AB reference).
    compile(&load("minimax.sexpr")).unwrap_or_else(|e| panic!("{e}"));
    compile(&load("alphabeta-build.sexpr")).unwrap_or_else(|e| panic!("{e}"));
    compile(&load("alphabeta.sexpr")).unwrap_or_else(|e| panic!("{e}"));
    compile(&load("tictactoe.sexpr")).unwrap_or_else(|e| panic!("{e}"));
    compile(&load("sudoku.sexpr")).unwrap_or_else(|e| panic!("{e}"));
    compile(&load("bitkit.sexpr")).unwrap_or_else(|e| panic!("{e}"));
    compile(&load("fold-early-exit.sexpr")).unwrap_or_else(|e| panic!("{e}"));
    compile(&load("negamax.sexpr")).unwrap_or_else(|e| panic!("{e}"));
    compile(&load("maze.sexpr")).unwrap_or_else(|e| panic!("{e}"));

    // Hyphenated definition names are identifiers (sugar Phase 5).
    compile("(def (mm-max (n Nat)) Nat n) (def (main) Nat (mm-max 1))")
        .unwrap_or_else(|e| panic!("hyphenated name should compile: {e}"));
}
