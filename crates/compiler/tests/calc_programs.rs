//! Calculation-style programs: Collatz, Mandelbrot, sort, top-k, RLE, GCD (C20), bytecode (L2).
mod common;
use common::{compile_src, run};
use runtime::singlethread::{boot, reduce};
use runtime::stats::Stats;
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

fn with_main_bool(src: &str, main: &str) -> String {
    let head = src.rsplit_once("(def (main)").unwrap().0;
    format!("{head}(def (main) Bool {main})\n")
}

/// S-expression string literal for a UTF-8 payload (minimal escapes).
fn string_lit(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn stopping(n: u32) -> u32 {
    let mut n = n;
    let mut steps = 0u32;
    while n != 1 {
        if n.is_multiple_of(2) {
            n /= 2;
        } else {
            n = 3 * n + 1;
        }
        steps += 1;
    }
    steps
}

fn sum_range(lo: u32, hi: u32) -> u32 {
    (lo..hi).map(stopping).sum()
}

// Q22.10 fixed point — must match the header in `programs/mandelbrot.sexpr`.
const MANDEL_FRAC: u32 = 10;
const MANDEL_W: u32 = 16;
const MANDEL_H: u32 = 16;
const MANDEL_LIMIT: u32 = 64;
const MANDEL_BOUND: i32 = 4 * (1 << MANDEL_FRAC);

fn mandel_escape(px: u32, py: u32) -> u32 {
    let cr = -2048 + 160 * px as i32;
    let ci = -1280 + 160 * py as i32;
    let mut zr = 0i32;
    let mut zi = 0i32;
    for n in 0..MANDEL_LIMIT {
        let zr2 = ((zr as i64 * zr as i64) >> MANDEL_FRAC) as i32;
        let zi2 = ((zi as i64 * zi as i64) >> MANDEL_FRAC) as i32;
        let mag2 = zr2 + zi2;
        if mag2 > MANDEL_BOUND {
            return n;
        }
        let zrzi = ((zr as i64 * zi as i64) >> MANDEL_FRAC) as i32;
        zr = zr2 - zi2 + cr;
        zi = zrzi + zrzi + ci;
    }
    MANDEL_LIMIT
}

fn mandelbrot_checksum() -> u32 {
    (0..MANDEL_H)
        .flat_map(|py| (0..MANDEL_W).map(move |px| mandel_escape(px, py)))
        .sum()
}

fn gcd_u32(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn sum_gcd_triangle(n: u32) -> u32 {
    let mut acc = 0u32;
    for i in 1..=n {
        for j in i..=n {
            acc += gcd_u32(i, j);
        }
    }
    acc
}

/// C20: sum of gcd(i, j) for 1 ≤ i ≤ j ≤ n.
#[test]
fn gcd_triangle_checksum() {
    let base = load("gcd.sexpr");
    for n in [10u32, 20, 30] {
        let expected = sum_gcd_triangle(n);
        let r = run(&with_main(&base, &format!("(sum-gcd 1 {n} 0)")));
        assert_eq!(r.result, format!("#{expected}u"), "n = {n}");
        println!("gcd n={n}: {} interactions", r.interactions);
    }
}

/// L2: bytecode tape PUSHI/MUL/ADD → 17.
#[test]
fn bytecode_vm_checksum() {
    let r = run(&load("bytecode.sexpr"));
    assert_eq!(r.result, "#17u");
    println!(
        "bytecode 3*4+5: {} interactions, peak live {}",
        r.interactions, r.live
    );
}

/// Known checksums for sum of Collatz stopping times on [1, hi).
#[test]
fn collatz_sum_range() {
    let base = load("collatz.sexpr");
    for hi in [32u32, 64, 128] {
        let expected = sum_range(1, hi);
        let r = run(&with_main(&base, &format!("(sum-range 1 {hi})")));
        assert_eq!(r.result, format!("#{expected}u"), "hi = {hi}");
        println!("collatz [1,{hi}): {} interactions", r.interactions);
    }
}

/// Nested-pair readback for a sorted `Vec n Nat` (high index first), matching the runtime printer.
fn vec_sorted_readback(mut values: Vec<u32>) -> String {
    values.sort();
    let mut items = values.iter().rev().map(|v| format!("#{v}u"));
    let last = items.next().unwrap();
    items.fold(last, |rest, v| format!("({v} {rest})"))
}

// Scrambled input in `programs/sort8.sexpr` — oracle is ascending permutation via Rust `sort`.
const SORT8_INPUT: &[u32] = &[37, 12, 51, 8, 23, 4, 19, 31];

fn top3_multiset_readback(input: &[u32]) -> String {
    let mut v: Vec<_> = input.to_vec();
    v.sort_unstable();
    vec_sorted_readback(v.into_iter().rev().take(3).collect())
}

/// `(sort v)` on eight values from `programs/sort8.sexpr` (sortnet / Batcher path end-to-end).
#[test]
fn batcher_sort8_end_to_end() {
    let expected = vec_sorted_readback(SORT8_INPUT.to_vec());
    let r = run(&load("sort8.sexpr"));
    assert_eq!(r.result, expected);
    println!(
        "sort8 n=8: oracle readback ok, {} interactions",
        r.interactions
    );
}

/// `(top 3 …)` selection network on the same eight values as `sort8.sexpr`.
#[test]
fn top3_of8_selection_network() {
    let expected = top3_multiset_readback(SORT8_INPUT);
    let r = run(&load("top3of8.sexpr"));
    assert_eq!(r.result, expected);
    println!(
        "top3of8 selection: oracle ok, {} interactions",
        r.interactions
    );
}

/// Deferred `(top k v)` (B2) with mid-network dead-min omit (B3).
#[test]
fn top3_of8_deferred_vector() {
    let expected = top3_multiset_readback(SORT8_INPUT);
    let multi = run(&load("top3of8.sexpr"));
    let deferred = run(&load("top3of8-vec.sexpr"));
    assert_eq!(deferred.result, expected);
    // Deferred pays vector destructure on top of the same selection network.
    assert!(
        deferred.interactions >= multi.interactions,
        "deferred {} I should be at least multi-arg {} I",
        deferred.interactions,
        multi.interactions
    );
    println!(
        "top3of8-vec deferred: oracle ok, {} interactions (multi-arg {})",
        deferred.interactions, multi.interactions
    );
}

fn stats_for_program(name: &str) -> Stats {
    let out = compile_src(&load(name));
    let program = common::ready(out.program);
    let (mut net, _) = boot(&program.book, program.id("main").unwrap());
    let mut stats = Stats::default();
    reduce(&mut net, &program.book, &mut stats);
    stats
}

/// Release-style rule shares for C36 (`#[ignore]` — run locally for plan numbers).
#[test]
#[ignore]
fn top3_c36_runtime_stats() {
    for name in [
        "sort8.sexpr",
        "top3of8.sexpr",
        "top3of8-vec.sexpr",
        "top3of8-sorttake.sexpr",
    ] {
        let stats = stats_for_program(name);
        eprintln!("\n=== {name} ===\n{stats}");
    }
}

/// Full `(sort v)` then take the three largest — baseline for C36.
#[test]
fn top3_of8_sort_then_take() {
    let expected = top3_multiset_readback(SORT8_INPUT);
    let r = run(&load("top3of8-sorttake.sexpr"));
    assert_eq!(r.result, expected);
    println!(
        "top3of8 sort-take: oracle ok, {} interactions",
        r.interactions
    );
}

/// `decode (encode s)` equals `s` via in-language `String` `==` (C2; ST↔MT).
#[test]
fn string_rle_round_trip() {
    let base = load("rle.sexpr");
    // Fixed CI strings — ASCII plus one non-ASCII scalar run (`ééa`).
    for s in ["aaabbc", "a", "", "ababa", "xxxyyz", "ééa"] {
        let lit = string_lit(s);
        let r = run(&with_main_bool(&base, &format!("(round-trip-ok {lit})")));
        assert_eq!(r.result, "#true", "round-trip-ok {s:?}");
        println!("rle round-trip {:?}: {} interactions", s, r.interactions);
    }
}

/// Sum of Mandelbrot escape counts on the 16×16 grid in `mandelbrot.sexpr`.
#[test]
fn mandelbrot_escape_checksum() {
    let expected = mandelbrot_checksum();
    assert_eq!(expected, 5199, "Rust oracle drifted");
    let r = run(&load("mandelbrot.sexpr"));
    assert_eq!(r.result, format!("#{expected}u"));
    println!(
        "mandelbrot 16×16: checksum {expected}, {} interactions",
        r.interactions
    );
}
/// `programs/higher-order.sexpr`: map and fold share their function with ω, and every function
/// passed is a pointer (step 4 of `work/quantities.md`). Both runtimes agree.
#[test]
fn higher_order_functions() {
    let src = load("higher-order.sexpr");
    assert_eq!(run(&src).result, "#483u");
    // A λ that captures `y` is a closure, so `map` may not share it.
    let closure = with_main(&src, "(let (y 2) (fold add 0 (map (fn (x Nat) (+ x y)) (range 3))))");
    let err = elaborator::elaborate(&closure).unwrap_err().0;
    assert!(err.contains("`map` shares its parameter `f`, so it needs a function pointer"), "{err}");
}
