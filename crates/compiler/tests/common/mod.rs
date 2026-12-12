//! Helpers shared by the end-to-end tests: run a compiled [`Program`] on the runtimes, and compile
//! and run source programs.
//!
//! Cargo compiles each file in `tests/` as its own crate, and each one includes this module with
//! `mod common;`. A file that leaves a helper unused would get a dead-code warning for it, hence the
//! `allow`.
#![allow(dead_code)]

use std::collections::HashSet;

use compiler::{compile_module, Emitted};
use elaborator::{elaborate_sexps, eval};

fn elaborate(src: &str) -> Result<lang::Module, elaborator::sexp::Error> {
    let (fresh, sexps) = desugar::from_src(src)?;
    elaborate_sexps(src, &sexps, &fresh)
}
use net::syntax::Program;
use runtime::multithread::Runtime;
use runtime::net::{self, Machine, Port, Side, Slot, Tag, Tracer, Value};
use runtime::singlethread::{Heap, Net, VecHeap, boot, reduce};
use runtime::stats::Stats;
use runtime::syntax::load_str;

pub struct Run {
    pub result: String,
    pub interactions: u64,
    pub live: usize, // nodes still allocated at the end: the probe for the result, plus the result's own
}

// Most interactions a test run may take. A wrongly wired net can reduce forever, and a test should
// fail rather than hang.
const BUDGET: u64 = 50_000_000;

// Stats, plus a panic when the run goes over its interaction budget.
struct Budgeted {
    budget: u64,
    stats: Stats,
}

impl Budgeted {
    fn new(budget: u64) -> Self {
        Self {
            budget,
            stats: Stats::default(),
        }
    }
}

impl Tracer for Budgeted {
    fn interaction(&mut self, a: Port, b: Port) {
        self.stats.interaction(a, b);
        assert!(
            self.stats.total() <= self.budget,
            "over {} interactions",
            self.budget
        );
    }
}

/// Ready a compiler or hand-built program for reduction (natives).
pub fn ready(mut program: Program) -> Program {
    program.book.compile_natives();
    program
}

pub fn run_ic(text: &str) -> Run {
    let program = load_str(text).unwrap_or_else(|e| panic!("{e} in\n{text}"));
    run_program(program, text)
}

pub fn run_program(program: Program, label: &str) -> Run {
    run_program_budget(program, label, BUDGET)
}

pub fn run_program_budget(program: Program, label: &str, budget: u64) -> Run {
    let program = ready(program);
    let (mut net, out) = boot(&program.book, program.id("main").unwrap());
    let mut stats = Budgeted::new(budget);
    reduce(&mut net, &program.book, &mut stats);
    let result = net.heap.get(out);
    assert_eq!(
        net.store.live(),
        held_handles(&net, result),
        "a handle leaked in\n{label}"
    );
    Run {
        result: program.readback(&net, result),
        interactions: stats.stats.total(),
        live: net.heap.live(),
    }
}

// Compiles and runs src on the single-threaded runtime, and checks two things: the multithreaded
// runtime, on four threads, gives the same result in the same number of interactions, and when the
// result is data, the reference evaluator gives it too.
pub fn run(src: &str) -> Run {
    run_with_budget(src, true, BUDGET)
}

/// Like [`run`], but allows a larger interaction budget (e.g. full tic-tac-toe tree).
pub fn run_budgeted(src: &str, budget: u64) -> Run {
    run_with_budget(src, true, budget)
}

// As `run`, but when counts_agree is false, skip the interaction-count check. After A1 (§6) the
// runtimes agree; random tests still use this escape hatch so a future mismatch is easy to bisect.
pub fn compile_src(src: &str) -> Emitted {
    let module = elaborate(src).unwrap_or_else(|e| panic!("{e}"));
    compile_module(module).unwrap_or_else(|e| panic!("{e}"))
}

fn compile(src: &str) -> Emitted {
    compile_src(src)
}

pub fn run_with(src: &str, counts_agree: bool) -> Run {
    run_with_budget(src, counts_agree, BUDGET)
}

fn run_with_budget(src: &str, counts_agree: bool, budget: u64) -> Run {
    let out = compile(src);
    let label = out.text();
    let single = run_program_budget(out.program.clone(), &label, budget);
    let program = ready(out.program);
    let mut rt = Runtime::new(&program.book, 1 << 16);
    let interactions = rt.run(program.id("main").unwrap(), 4);
    assert_eq!(
        rt.store.live(),
        held_handles_mt(&rt, rt.result()),
        "a handle leaked in\n{label}"
    );
    assert_eq!(
        program.readback(&rt, rt.result()),
        single.result,
        "the runtimes disagree on\n{label}"
    );
    if counts_agree {
        assert_eq!(
            interactions, single.interactions,
            "the runtimes disagree on\n{label}"
        );
    }

    // The evaluator runs the specialized program: a match on a length needs the length, which
    // is gone by run time.
    let module = elaborate(src).unwrap();
    let expected = eval::run(src, &module).unwrap_or_else(|e| panic!("the evaluator fails: {e}"));
    if expected.is_data() {
        assert_eq!(
            single.result,
            expected.to_string(),
            "the net and the evaluator disagree on\n{label}"
        );
    }
    single
}

// Runs `main` on one input stream. The host builds `input` as a `CON` chain ended by `*`, and
// meets `@main`'s root with `(input result)`. `main` must take one `Stream` parameter.
pub fn run_applied(src: &str, input: &[u32]) -> String {
    let out = compile(src);
    let label = out.text();
    let program = ready(out.program);
    let mut net = Net::<VecHeap>::default();
    let probe = Slot::new(net.alloc(), Side::L);
    let mut tail = Port::new(Tag::Era, 0, 0);
    for &n in input.iter().rev() {
        tail = net::con(&mut net, Port::val(Value::u32(n)), tail);
    }
    let app = net::con(&mut net, tail, Port::var(probe));
    net.expand(
        &program.book,
        Port::new(Tag::Ref, 0, program.id("main").unwrap()),
        app,
    );
    reduce(&mut net, &program.book, &mut net::NoTrace);
    let result = net.heap.get(probe);
    assert_eq!(
        net.store.live(),
        held_handles(&net, result),
        "a handle leaked in\n{label}"
    );
    program.readback(&net, result)
}

// How many store objects are still reachable from `p`. `store.live()` above this is a leak: a
// handle the net dropped without releasing, or a literal cache that outlived the run.
fn held_handles(net: &Net<VecHeap>, p: Port) -> usize {
    let mut seen_nodes = HashSet::new();
    let mut seen_slots = HashSet::new();
    let mut handles = HashSet::new();
    walk_single(net, p, &mut seen_nodes, &mut seen_slots, &mut handles);
    handles.len()
}

fn walk_single(
    net: &Net<VecHeap>,
    p: Port,
    seen_nodes: &mut HashSet<u32>,
    seen_slots: &mut HashSet<u64>,
    handles: &mut HashSet<u32>,
) {
    match p.tag() {
        Tag::Val => {
            if p.value().as_stored().is_some() {
                handles.insert(p.payload());
            }
        }
        Tag::Var => {
            if !seen_slots.insert(p.slot().0) {
                return;
            }
            walk_single(net, net.heap.get(p.slot()), seen_nodes, seen_slots, handles);
        }
        Tag::Era | Tag::Ref => {}
        _ if p.is_node() => {
            if !seen_nodes.insert(p.addr().0) {
                return;
            }
            let l = net.heap.get(Slot::new(p.addr(), Side::L));
            let r = net.heap.get(Slot::new(p.addr(), Side::R));
            walk_single(net, l, seen_nodes, seen_slots, handles);
            walk_single(net, r, seen_nodes, seen_slots, handles);
        }
        _ => {}
    }
}

fn held_handles_mt(rt: &Runtime, p: Port) -> usize {
    let mut seen_nodes = HashSet::new();
    let mut handles = HashSet::new();
    walk_mt(rt, p, &mut seen_nodes, &mut handles);
    handles.len()
}

fn walk_mt(rt: &Runtime, p: Port, seen_nodes: &mut HashSet<u32>, handles: &mut HashSet<u32>) {
    let p = rt.resolve(p);
    match p.tag() {
        Tag::Val => {
            if p.value().as_stored().is_some() {
                handles.insert(p.payload());
            }
        }
        Tag::Era | Tag::Ref | Tag::Var => {}
        _ if p.is_node() => {
            if !seen_nodes.insert(p.addr().0) {
                return;
            }
            walk_mt(rt, rt.slot(Slot::new(p.addr(), Side::L)), seen_nodes, handles);
            walk_mt(rt, rt.slot(Slot::new(p.addr(), Side::R)), seen_nodes, handles);
        }
        _ => {}
    }
}
