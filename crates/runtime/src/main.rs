// Run a program: parse a .ic file, assemble it, reduce @main, and print the result.
// Usage, from the repo root:
//   cargo run --release -- [--threads N] [--nodes N] [--stats] <file.ic>
//   cargo run --release -- --census <file.ic>   # bit / field census (node-layout Phase 0)
//   cargo run --release -- --threads N --profile <file.ic>  # park wait, store-mutex wait, steals
//   cargo run --release -- --walk <file.ic>     # TUI: graph + select active edges
//   cargo run --release -- --dot <file.ic>      # Graphviz on stdout
//   cargo run --release -- --trace out.json <file.ic>  # the run, round by round, as JSON (trace.rs)
//
// With one thread (the default) the single-threaded runtime runs. With more, the multithreaded one
// does, on a heap with room for --nodes nodes. --stats prints interactions per rule, peak live
// nodes and span, and needs the single-threaded runtime. --census is the same constraint: it
// histograms ports (templates + interaction principals). --profile needs more than one thread.
// --no-fuse calls,dups,copies (or all) turns fusions off, to measure what each saves
// (runtime-notes §5, "Fused calls"); the interactions each fusion did in place are printed.
// Timed runs print IPS, WPI (work per interaction), and WPS (packed work per second).

use std::{env, fs, process, time::Instant};

use runtime::census::Census;
use runtime::multithread::Runtime;
use runtime::net::{Fused, Fusion, Port, Tracer};
use runtime::singlethread::{boot, peek_redex, reduce, Heap};
use runtime::stats::Stats;
use runtime::syntax::load_str;
use runtime::viz::{to_dot, walk};

const USAGE: &str = "usage: runtime [--threads N] [--nodes N] [--no-fuse calls,dups,copies|all] \
     [--stats | --census | --profile | --walk | --dot | --trace out.json] <file.ic>";

// `--no-fuse`'s list: which fusions to turn off.
fn no_fuse(list: Option<String>) -> Fusion {
    let mut fusion = Fusion::ALL;
    for name in list.unwrap_or_else(|| fail(USAGE)).split(',') {
        match name {
            "calls" => fusion.calls = false,
            "dups" => fusion.dup_trees = false,
            "copies" => fusion.copies = false,
            "all" => fusion = Fusion::NONE,
            _ => fail(format!("--no-fuse: unknown fusion `{name}`; use calls, dups, copies or all")),
        }
    }
    fusion
}

fn report_fused(fused: Fused) {
    if fused.total() > 0 || fused.oper_oneshot > 0 {
        eprintln!(
            "fused       {:>12}  (calls {}, dup trees {}, copies {}; oper oneshot {})",
            fused.total(),
            fused.calls,
            fused.dup_trees,
            fused.copies,
            fused.oper_oneshot
        );
    }
}

fn fmt_rate(rate: f64) -> String {
    if rate >= 1_000_000.0 {
        format!("{:.1} M", rate / 1_000_000.0)
    } else {
        format!("{:.0}", rate)
    }
}

// IPS, WPI, WPS for a timed run (Spencer, 2026-11-13, WPI metric).
// WPI = (interactions + packed) / interactions; WPS = (interactions + packed) / seconds.
fn report_rates(interactions: u64, packed: u64, elapsed: std::time::Duration) {
    let secs = elapsed.as_secs_f64();
    if secs <= 0.0 || interactions == 0 {
        return;
    }
    let work = interactions + packed;
    let ips = interactions as f64 / secs;
    let wpi = work as f64 / interactions as f64;
    let wps = work as f64 / secs;
    eprintln!("IPS         {:>12}", fmt_rate(ips));
    eprintln!("WPI         {:>12.3}", wpi);
    eprintln!("WPS         {:>12}", fmt_rate(wps));
}

// Counts interactions, for a rough speed figure.
struct Count(u64);

impl Tracer for Count {
    fn interaction(&mut self, _: Port, _: Port) {
        self.0 += 1;
    }
}

fn fail(msg: impl std::fmt::Display) -> ! {
    eprintln!("{msg}");
    process::exit(1)
}

fn number(arg: Option<String>) -> usize {
    match arg.as_deref().map(str::parse) {
        Some(Ok(n)) if n > 0 => n,
        _ => fail(USAGE),
    }
}

fn main() {
    let mut threads = 1;
    let mut nodes = 1 << 20;
    let mut stats = false;
    let mut census = false;
    let mut profile = false;
    let mut walk_mode = false;
    let mut dot = false;
    let mut trace_file: Option<String> = None;
    let mut path = None;
    let mut fusion = Fusion::ALL;
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--threads" => threads = number(args.next()),
            "--nodes" => nodes = number(args.next()),
            "--stats" => stats = true,
            "--census" => census = true,
            "--profile" => profile = true,
            "--walk" => walk_mode = true,
            "--dot" => dot = true,
            "--trace" => trace_file = Some(args.next().unwrap_or_else(|| fail(USAGE))),
            "--no-fuse" => fusion = no_fuse(args.next()),
            _ if path.is_none() && !arg.starts_with("--") => path = Some(arg),
            _ => fail(USAGE),
        }
    }
    let Some(path) = path else { fail(USAGE) };
    let trace = trace_file.is_some();
    if (stats || census || walk_mode || dot || trace) && threads > 1 {
        fail("--stats / --census / --walk / --dot / --trace need the single-threaded runtime");
    }
    if profile && threads <= 1 {
        fail("--profile needs --threads N with N > 1");
    }
    if [stats, census, profile, walk_mode, dot, trace].iter().filter(|&&x| x).count() > 1 {
        fail("use only one of --stats, --census, --profile, --walk, --dot, --trace");
    }

    let src = fs::read_to_string(&path).unwrap_or_else(|e| fail(format!("{path}: {e}")));
    let program = load_str(&src).unwrap_or_else(|e| fail(format!("{path}: {e}")));
    let main = program.id("main").unwrap_or_else(|| fail(format!("{path}: no @main")));

    if let Some(file) = trace_file {
        let t = runtime::trace::trace(&program, main).unwrap_or_else(|e| fail(format!("{path}: {e}")));
        fs::write(&file, t.to_json()).unwrap_or_else(|e| fail(format!("{file}: {e}")));
        println!("{}", t.result);
        eprintln!("{} rounds, {} interactions, written to {file}", t.rounds.len(), t.interactions);
    } else if walk_mode {
        walk(program, main).unwrap_or_else(|e| fail(format!("walk: {e}")));
    } else if dot {
        let (net, out) = boot(&program.book, main);
        let next = peek_redex(&net);
        print!("{}", to_dot(&net, out, next, Some(&program.names)));
    } else if stats {
        let (mut net, out) = boot(&program.book, main);
        net.fusion = fusion;
        let mut stats = Stats::default();
        let start = Instant::now();
        reduce(&mut net, &program.book, &mut stats);
        let elapsed = start.elapsed();
        println!("{}", program.readback(&net, net.heap.get(out)));
        eprintln!("{stats}\ntime        {elapsed:>12.2?}");
        report_rates(stats.total(), net.fused.packed(), elapsed);
        report_fused(net.fused);
    } else if census {
        let (mut net, out) = boot(&program.book, main);
        net.fusion = fusion;
        let mut census = Census::default();
        census.observe_book(&program.book);
        let start = Instant::now();
        reduce(&mut net, &program.book, &mut census);
        let elapsed = start.elapsed();
        println!("{}", program.readback(&net, net.heap.get(out)));
        eprintln!("{census}\ntime        {elapsed:>12.2?}");
        report_fused(net.fused);
    } else if threads == 1 {
        let (mut net, out) = boot(&program.book, main);
        net.fusion = fusion;
        let mut count = Count(0);
        let start = Instant::now();
        reduce(&mut net, &program.book, &mut count);
        let elapsed = start.elapsed();
        println!("{}", program.readback(&net, net.heap.get(out)));
        eprintln!("{} interactions in {elapsed:.2?}", count.0);
        report_rates(count.0, net.fused.packed(), elapsed);
        report_fused(net.fused);
    } else if profile {
        let mut rt = Runtime::new(&program.book, nodes);
        rt.fusion = fusion;
        let start = Instant::now();
        let (interactions, prof) = rt.run_profiled(main, threads);
        let elapsed = start.elapsed();
        println!("{}", program.readback(&rt, rt.result()));
        eprintln!("{interactions} interactions in {elapsed:.2?} on {threads} threads");
        report_rates(interactions, rt.fused().packed(), elapsed);
        report_fused(rt.fused());
        eprintln!("{prof}");
    } else {
        let mut rt = Runtime::new(&program.book, nodes);
        rt.fusion = fusion;
        let start = Instant::now();
        let interactions = rt.run(main, threads);
        let elapsed = start.elapsed();
        println!("{}", program.readback(&rt, rt.result()));
        eprintln!("{interactions} interactions in {elapsed:.2?} on {threads} threads");
        report_rates(interactions, rt.fused().packed(), elapsed);
        report_fused(rt.fused());
    }
}
