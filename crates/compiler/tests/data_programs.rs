//! High-level programs over lots of data: List merge sort, Array histogram and sieve.
mod common;
use common::run;
use std::fs;

fn load(name: &str) -> String {
    let path = format!("{}/../../programs/{name}", env!("CARGO_MANIFEST_DIR"));
    fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"))
}

// Runs f on a thread with a 256 MB stack. The reference evaluator's values are nested `Box`ed
// pairs, and cloning or dropping a long List recurses once per cell, outside `crate::deep`
// (runtime-notes §9, "Programs over lots of data"). Without this, debug builds overflow near 500.
fn big_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap();
}

fn with_main(src: &str, main: &str) -> String {
    let head = src.rsplit_once("(def (main)").unwrap().0;
    format!("{head}(def (main) Nat {main})\n")
}

// The checksum msort.sexpr computes, in Rust: sum of (i + 1) * x over the sorted list, mod
// 1000000007. Taking the remainder at each step, as the program does, gives the same result.
fn msort_expected(n: u32, seed: u32) -> u32 {
    let mut s = seed;
    let mut xs: Vec<u32> = (0..n)
        .map(|_| {
            s = (s + 389) % 1000;
            s
        })
        .collect();
    xs.sort();
    let sum: u64 = xs.iter().enumerate().map(|(i, &x)| (i as u64 + 1) * x as u64).sum();
    (sum % 1_000_000_007) as u32
}

#[test]
fn msort_scales() {
    big_stack(|| {
        let base = load("msort.sexpr");
        for n in [10u32, 100, 1000] {
            let r = run(&with_main(&base, &format!("(check (msort (gen {n} 7)) 1)")));
            assert_eq!(r.result, format!("#{}u", msort_expected(n, 7)), "n = {n}");
            let nlogn = n as f64 * (n as f64).log2();
            println!(
                "msort n={n}: {} interactions, {:.1} per n log n",
                r.interactions,
                r.interactions as f64 / nlogn
            );
        }
    });
}

#[test]
fn sieve_counts_primes() {
    big_stack(|| {
        let base = load("sieve.sexpr");
        for (n, primes) in [(100u32, 25u32), (1000, 168), (5000, 669)] {
            let r = run(&with_main(&base, &format!("(sieve (array {n}) 2 {n} 0)")));
            assert_eq!(r.result, format!("#{primes}u"), "n = {n}");
            println!("sieve n={n}: {} interactions", r.interactions);
        }
    });
}

/// R7 / D2: hot get+set on one Array; checksum = n × rounds.
#[test]
fn hot_getset_checksum() {
    let base = load("hot-getset.sexpr");
    // Default main: n=64, r=8 → 512.
    let r = run(&base);
    assert_eq!(r.result, "#512u");
    println!("hot-getset n=64 r=8: {} interactions", r.interactions);
    for (n, rounds, expected) in [(16u32, 4u32, 64u32), (32, 8, 256)] {
        let r = run(&with_main(
            &base,
            &format!("(checksum (rounds (array {n}) {rounds} {n}) 0 {n} 0)"),
        ));
        assert_eq!(r.result, format!("#{expected}u"), "n={n} r={rounds}");
        println!("hot-getset n={n} r={rounds}: {} interactions", r.interactions);
    }
}

#[test]
fn histogram_largest_bucket() {
    big_stack(|| {
        let base = load("histogram.sexpr");
        // The generator steps by 389 mod 1000, so n values fill the 1000 buckets evenly.
        for (n, buckets, largest) in [(1000u32, 1000u32, 1u32), (3000, 1000, 3), (3000, 5000, 3)] {
            let r = run(&with_main(
                &base,
                &format!("(largest (count (gen {n} 7) (array {buckets})) 0 0)"),
            ));
            assert_eq!(
                r.result,
                format!("#{largest}u"),
                "n = {n}, buckets = {buckets}"
            );
            println!(
                "histogram n={n} buckets={buckets}: {} interactions",
                r.interactions
            );
        }
    });
}

// fingertree.sexpr's workload, on a VecDeque. `build` conses at even k and snocs at odd k, counting
// k down from n, so the oracle has to follow the same order.
fn ft_build(n: u32, seed: u32) -> std::collections::VecDeque<u32> {
    let mut s = seed;
    let mut t = std::collections::VecDeque::new();
    for k in (1..=n).rev() {
        s = (s + 389) % 1000;
        if k % 2 == 0 {
            t.push_front(s);
        } else {
            t.push_back(s);
        }
    }
    t
}

fn ft_drain<'a>(xs: impl Iterator<Item = &'a u32>) -> u32 {
    let sum: u64 = xs.enumerate().map(|(i, &x)| (i as u64 + 1) * x as u64).sum();
    (sum % 1_000_000_007) as u32
}

fn ft_expected(which: &str, n: u32) -> u32 {
    match which {
        "linear" | "indexed" => {
            let mut t = ft_build(n, 7);
            t.extend(ft_build(n, 11));
            if which == "linear" {
                t.len() as u32 + ft_drain(t.iter())
            } else {
                t.iter().step_by(7).sum()
            }
        }
        "single" => ft_drain(std::iter::once(&1).chain(ft_build(n, 7).iter())),
        "shared" => {
            let t = ft_build(n, 7);
            let front = std::iter::once(&1).chain(t.iter());
            let back = t.iter().chain(std::iter::once(&2));
            ft_drain(front) + ft_drain(back)
        }
        _ => unreachable!(),
    }
}

/// Finger trees with cached sizes (node-redesign Q12): cons, snoc, concat, uncons and indexing,
/// against a VecDeque. `shared` uses one tree twice, so the net copies it with `DUP`s; `single`
/// is the same work on one use. `fingertree.sexpr` is the hand-written 2-3 tree; the
/// `fingertree-k*.sexpr` files are fan-out k, from `cargo run -p compiler --example gen_fingertree`.
#[test]
fn fingertree_matches_a_deque() {
    big_stack(|| {
        for file in [
            "fingertree.sexpr",
            "fingertree-k3.sexpr",
            "fingertree-k4.sexpr",
            "fingertree-k5.sexpr",
            "fingertree-k6.sexpr",
            "fingertree-k8.sexpr",
        ] {
            let base = load(file);
            for which in ["linear", "indexed", "single", "shared"] {
                for n in [1u32, 2, 5, 13, 100, 400] {
                    let r = run(&with_main(&base, &format!("({which} {n})")));
                    assert_eq!(r.result, format!("#{}u", ft_expected(which, n)), "{file} {which} {n}");
                    println!(
                        "{file} {which} n={n}: {} interactions, {:.1} per n",
                        r.interactions,
                        r.interactions as f64 / n as f64
                    );
                }
            }
        }
    });
}
