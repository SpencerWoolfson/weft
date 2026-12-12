//! Interactions-per-second corpus (runtime-notes §7 Performance guards, §11.8).
//!
//!   cargo bench -p runtime --bench ips
//!
//! Criterion iters time wall clock. The one-shot section prints IPS for each program, then a
//! thread-scaling table (ST + MT 1/2/4/8) with matching interaction counts (A1).

use std::hint::black_box;
use std::time::{Duration, Instant};

use criterion::{Criterion, criterion_group, criterion_main};
use runtime::generated::dispatch;
use runtime::multithread::Runtime;
use runtime::net::{Book, NoTrace, Port, Tracer};
use runtime::singlethread::{Heap, Net, VecHeap, boot, reduce, reduce_with};
use runtime::syntax::{load_str, Program};

fn run_st(src: &str) {
    let program = load_str(src).unwrap();
    let main = program.id("main").unwrap();
    let (mut net, _) = boot(&program.book, main);
    reduce(&mut net, &program.book, &mut NoTrace);
    black_box(net.heap.live());
}

// straight-line-calls step 9: the generated-dispatch counterpart to `run_st`, one per corpus
// program since each has its own `dispatch::try_ref_*` function (plain fn items, not a runtime
// parameter — see `generated::tests` for why a bare generic path doesn't substitute for this).
fn run_st_generated(src: &str, try_ref: fn(&mut Net<VecHeap>, &Book, Port, Port) -> bool) {
    let program = load_str(src).unwrap();
    let main = program.id("main").unwrap();
    let (mut net, _) = boot(&program.book, main);
    reduce_with(&mut net, &program.book, &mut NoTrace, try_ref);
    black_box(net.heap.live());
}

fn fib_src(n: u32) -> String {
    include_str!("../programs/fib.ic").replace("#10u", &format!("#{n}u"))
}

fn bep_src(n: u32) -> String {
    include_str!("../programs/bep.ic").replace("#10u", &format!("#{n}u"))
}

struct Count(u64);

impl Tracer for Count {
    fn interaction(&mut self, _: Port, _: Port) {
        self.0 += 1;
    }
}

fn st_count(program: &Program) -> (String, u64, Duration) {
    let main = program.id("main").unwrap();
    let (mut net, out) = boot(&program.book, main);
    let mut count = Count(0);
    let t0 = Instant::now();
    reduce(&mut net, &program.book, &mut count);
    let dt = t0.elapsed();
    (program.readback(&net, net.heap.get(out)), count.0, dt)
}

// step 9: as `st_count`, but through generated dispatch instead of the interpreter.
fn st_count_generated(
    program: &Program,
    try_ref: fn(&mut Net<VecHeap>, &Book, Port, Port) -> bool,
) -> (String, u64, Duration) {
    let main = program.id("main").unwrap();
    let (mut net, out) = boot(&program.book, main);
    let mut count = Count(0);
    let t0 = Instant::now();
    reduce_with(&mut net, &program.book, &mut count, try_ref);
    let dt = t0.elapsed();
    (program.readback(&net, net.heap.get(out)), count.0, dt)
}

fn mt_count(program: &Program, threads: usize) -> (String, u64, Duration) {
    let main = program.id("main").unwrap();
    let mut rt = Runtime::new(&program.book, 1 << 20);
    let t0 = Instant::now();
    let n = rt.run(main, threads);
    let dt = t0.elapsed();
    (program.readback(&rt, rt.result()), n, dt)
}

fn ips_of(count: u64, dt: Duration) -> f64 {
    let secs = dt.as_secs_f64();
    if secs <= 0.0 {
        0.0
    } else {
        count as f64 / secs
    }
}

fn fmt_ips(ips: f64) -> String {
    if ips >= 1_000_000.0 {
        format!("{:.1} M", ips / 1_000_000.0)
    } else {
        format!("{:.0}", ips)
    }
}

fn ips(c: &mut Criterion) {
    let fib20 = fib_src(20);
    let bep16 = bep_src(16);
    let bs = include_str!("../programs/bs.ic").to_string();
    let sieve = include_str!("../programs/sieve.ic").to_string();
    let msort = include_str!("../programs/msort.ic").to_string();
    let ab = include_str!("../programs/alphabeta.ic").to_string();

    c.bench_function("fib20", |b| b.iter(|| run_st(black_box(&fib20))));
    c.bench_function("bep16", |b| b.iter(|| run_st(black_box(&bep16))));
    c.bench_function("bs4", |b| b.iter(|| run_st(black_box(&bs))));
    c.bench_function("sieve1k", |b| b.iter(|| run_st(black_box(&sieve))));
    c.bench_function("msort1k", |b| b.iter(|| run_st(black_box(&msort))));
    c.bench_function("ab4", |b| b.iter(|| run_st(black_box(&ab))));

    // step 9: the same six programs, run through generated dispatch instead of the interpreter.
    c.bench_function("fib20_generated", |b| b.iter(|| run_st_generated(black_box(&fib20), dispatch::try_ref_fib)));
    c.bench_function("bep16_generated", |b| b.iter(|| run_st_generated(black_box(&bep16), dispatch::try_ref_bep)));
    c.bench_function("bs4_generated", |b| b.iter(|| run_st_generated(black_box(&bs), dispatch::try_ref_bs)));
    c.bench_function("sieve1k_generated", |b| {
        b.iter(|| run_st_generated(black_box(&sieve), dispatch::try_ref_sieve))
    });
    c.bench_function("msort1k_generated", |b| {
        b.iter(|| run_st_generated(black_box(&msort), dispatch::try_ref_msort))
    });
    c.bench_function("ab4_generated", |b| b.iter(|| run_st_generated(black_box(&ab), dispatch::try_ref_alphabeta)));

    // One-shot IPS so a human can read interactions/s without Criterion's noise.
    let oneshot = [
        ("fib20", fib20.as_str()),
        ("bep16", bep16.as_str()),
        ("bs4", bs.as_str()),
        ("sieve1k", sieve.as_str()),
        ("msort1k", msort.as_str()),
        ("ab4", ab.as_str()),
    ];
    eprintln!("\n--- one-shot IPS (single-threaded) ---");
    for (name, src) in oneshot {
        let program = load_str(src).unwrap();
        let (_, count, dt) = st_count(&program);
        eprintln!(
            "{name}: {count} interactions in {:.4}s → {} IPS",
            dt.as_secs_f64(),
            fmt_ips(ips_of(count, dt))
        );
    }

    // step 9: generated dispatch vs. the interpreter, at the plan's own sizes (fib(30), msort
    // 100,000, sieve 10^6 — the same three Phase A step 3 measured against HEAD). Interaction
    // counts must agree (A1); the only thing this compares is how fast getting there was.
    // Same substitutions as Phase 0/`research/straight-line-calls-flat.md` §7's reproduce script,
    // and as `runtime/build.rs`'s own `sieve1m`/`msort100k` entries — *must* match build.rs exactly,
    // since those entries' dispatch functions were compiled from text built this same way. (Reusing
    // the plain `sieve`/`msort` dispatch here was the step-9 bug this comment now guards against: a
    // definition that bakes a constant into its own body, like `@sieve.c2_1000`'s `.LT #1000u`,
    // compiles that value into the generated function at build time — rewriting the *source text*
    // afterward doesn't touch it, so the generated run silently computed π(1000) = 168 instead of
    // π(1,000,000) = 78,498. `build.rs` generates a dedicated `sieve1m`/`msort100k` dispatch from
    // the rescaled text instead, exactly as it does for every other corpus entry.)
    let fib30 = fib_src(30);
    let msort100k = include_str!("../programs/msort.ic").replace("#1000u ~ ?[@gen", "#100000u ~ ?[@gen");
    let sieve1m = include_str!("../programs/sieve.ic").replace("1000", "1000000");
    let generated = [
        ("fib30", fib30.as_str(), dispatch::try_ref_fib as fn(&mut Net<VecHeap>, &Book, Port, Port) -> bool),
        ("msort100k", msort100k.as_str(), dispatch::try_ref_msort100k),
        ("sieve1m", sieve1m.as_str(), dispatch::try_ref_sieve1m),
    ];
    eprintln!("\n--- generated dispatch vs. the interpreter (single-threaded, interactions must match) ---");
    eprintln!("{:<12} {:>8} {:>14} {:>10} {:>10} {:>8}", "program", "which", "interactions", "time", "IPS", "speedup");
    for (name, src, try_ref) in generated {
        let program = load_str(src).unwrap();
        let (plain_res, plain_n, plain_dt) = st_count(&program);
        let plain_ips = ips_of(plain_n, plain_dt);
        eprintln!(
            "{name:<12} {:>8} {plain_n:>14} {:>10.4?} {:>10} {:>8}",
            "plain",
            plain_dt,
            fmt_ips(plain_ips),
            "1.00×"
        );
        let (gen_res, gen_n, gen_dt) = st_count_generated(&program, try_ref);
        assert_eq!(gen_res, plain_res, "{name} generated result");
        assert_eq!(gen_n, plain_n, "{name} generated interactions (A1)");
        let speedup = plain_dt.as_secs_f64() / gen_dt.as_secs_f64().max(1e-12);
        eprintln!(
            "{name:<12} {:>8} {gen_n:>14} {:>10.4?} {:>10} {speedup:>7.2}×",
            "gen",
            gen_dt,
            fmt_ips(ips_of(gen_n, gen_dt))
        );
    }

    // Thread scaling: ST + MT at 1/2/4/8. Counts must agree (A1).
    let fib24 = fib_src(24);
    let scale = [("fib24", fib24.as_str()), ("sieve1k", sieve.as_str())];
    eprintln!("\n--- thread scaling (interactions must match) ---");
    eprintln!(
        "{:<10} {:>8} {:>14} {:>10} {:>10} {:>8}",
        "program", "threads", "interactions", "time", "IPS", "speedup"
    );
    for (name, src) in scale {
        let program = load_str(src).unwrap();
        let (st_res, st_n, st_dt) = st_count(&program);
        let st_ips = ips_of(st_n, st_dt);
        eprintln!(
            "{name:<10} {:>8} {st_n:>14} {:>10.4?} {:>10} {:>8}",
            "ST",
            st_dt,
            fmt_ips(st_ips),
            "1.00×"
        );
        let mut base_mt = None;
        for threads in [1usize, 2, 4, 8] {
            let (res, n, dt) = mt_count(&program, threads);
            assert_eq!(res, st_res, "{name} MT{threads} result");
            assert_eq!(n, st_n, "{name} MT{threads} interactions (A1)");
            let base = *base_mt.get_or_insert(dt);
            let speedup = base.as_secs_f64() / dt.as_secs_f64().max(1e-12);
            eprintln!(
                "{name:<10} {threads:>8} {n:>14} {dt:>10.4?} {:>10} {speedup:>7.2}×",
                fmt_ips(ips_of(n, dt))
            );
        }
    }
}

criterion_group!(benches, ips);
criterion_main!(benches);
