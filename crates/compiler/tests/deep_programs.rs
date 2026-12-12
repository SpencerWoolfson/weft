//! Deeply nested programs compile and run without overflowing the stack (`work/pipeline-audit.md`
//! §3.1). Hand-written recursive passes grow their stack through `deep` (`CLAUDE.md`, "Design
//! rules"). Derived code (`Clone`, freeing a tree) can't call `deep`, so compiling runs on one large
//! stack, `sexp::with_stack`, as `host` does; these tests check that the two together are enough.

mod common;

use common::run_program;

// Compile, run and print a program in either syntax; `path` only picks the syntax by its
// extension. All on one large stack, as `host` does: derived `Clone`, freeing a tree and printing
// a deep result recurse once per level, and `deep` can't reach them.
fn run(path: &str, src: &str) -> String {
    sexp::with_stack(|| run_program(compile(path, src), path).result)
}

fn compile(path: &str, src: &str) -> net::syntax::Program {
    let (fresh, sexps) = desugar::from_path_src(path, src).unwrap_or_else(|e| panic!("{path}: {e}"));
    let module = elaborator::elaborate_sexps_in(src, &sexps, &fresh, lang::Syntax::of_path(path))
        .unwrap_or_else(|e| panic!("{path}: {e}"));
    compiler::compile_module(module).unwrap_or_else(|e| panic!("{path}: {e}")).program
}

const DEPTH: usize = 50_000;

// `let x0 = 0; let x1 = x0 + 1; …`, returning the last: n - 1.
fn let_chain_wf(n: usize) -> String {
    let mut s = String::from("fn main() -> Nat {\n    let x0 = 0;\n");
    for i in 1..n {
        s += &format!("    let x{i} = x{} + 1;\n", i - 1);
    }
    s += &format!("    x{}\n}}\n", n - 1);
    s
}

fn let_chain_sexpr(n: usize) -> String {
    let mut body = format!("x{}", n - 1);
    for i in (1..n).rev() {
        body = format!("(let (x{i} (+ x{} 1)) {body})", i - 1);
    }
    format!("(def (main) Nat (let (x0 0) {body}))\n")
}

// `1 + 1 + … + 1`, left-nested: DEPTH.
fn sum_wf(n: usize) -> String {
    format!("fn main() -> Nat {{\n    {}\n}}\n", vec!["1"; n].join(" + "))
}

fn sum_sexpr(n: usize) -> String {
    let mut s = String::from("1");
    for _ in 1..n {
        s = format!("(+ {s} 1)");
    }
    format!("(def (main) Nat {s})\n")
}

#[test]
fn a_long_let_chain_compiles_in_both_syntaxes() {
    let want = format!("#{}u", DEPTH - 1);
    for (path, src) in [("deep.wf", let_chain_wf(DEPTH)), ("deep.sexpr", let_chain_sexpr(DEPTH))] {
        assert_eq!(run(path, &src), want, "{path}");
    }
}

#[test]
fn a_long_sum_compiles_in_both_syntaxes() {
    let want = format!("#{DEPTH}u");
    for (path, src) in [("sum.wf", sum_wf(DEPTH)), ("sum.sexpr", sum_sexpr(DEPTH))] {
        assert_eq!(run(path, &src), want, "{path}");
    }
}

// `sort` expands to one `let` per comparator, about 24,000 for 1,024 elements. The derived `Clone`
// of that chain overflowed the compiler's stack before compiling ran inside `with_stack`.
#[test]
fn sorting_1024_numbers_compiles() {
    let n = 1024;
    let xs: Vec<String> = (1..=n).rev().map(|i| i.to_string()).collect();
    let src = format!("fn main() -> Vec<Nat, {n}> {{\n    sort([{}])\n}}\n", xs.join(", "));
    let result = run("sort.wf", &src);
    // A vector reads back as nested pairs: `(#1u (#2u … #1024u))`.
    let want = (1..n).map(|i| format!("(#{i}u ")).collect::<String>() + &format!("#{n}u");
    assert!(result.starts_with(&want), "not sorted: {}…", &result[..result.len().min(80)]);
}
