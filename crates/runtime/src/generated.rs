//! Hand-written straight-line expansion, step 4 of `plans/straight-line-calls.md` (option B).
//!
//! `fib_n_fused` does exactly what `Net::expand_fused` / `Worker::expand_fused` do today for
//! `@fib_n`'s one fused shape, as a fixed sequence of statements instead of a loop over a
//! `FusedPlan`. It calls nothing but `Machine` — no new trait was needed; see the plan's Notes for
//! why. This is a proof that the design works, not the generator: a real one (step 5 onward) reads
//! `net::native::NativeDef` and emits one function like this per definition.
//!
//! Template (`runtime/programs/fib.ic`):
//! ```text
//! @fib_n = (n (* r))
//!   n  ~ {n0 n1}
//!   n0 ~ $(.SB #1u p)
//!   n1 ~ $(.SB #2u q)
//!   p  ~ ?[@fib_0 @fib_1 @fib_n](* a)
//!   q  ~ ?[@fib_0 @fib_1 @fib_n](* b)
//!   a  ~ $(.AD b r)
//! ```
//! Root pattern: node 0 is `(n (* r))`, node 1 is `(* r)`. The shape built here is the one
//! `dispatch`'s default branch always produces (`n >= 2`), where both pattern nodes fuse: the
//! caller's node 0 and node 1 are never allocated, only read (for `n`, at `Side::L` of node 0, and
//! for the final result wire, at `Side::R` of node 1) and then freed. Everything else — the `DUP`,
//! the two one-shot `.SB` operations, the two dispatch tables, and the non-lit `.AD` — is a fixed
//! list of six nodes with no per-call decision, confirmed against the real `net::native::NativeDef`
//! this definition compiles to (`NativeDef::fused[1]`, the shape where both pattern nodes bind) by
//! a scratch dump, not kept in the tree.

use crate::net::{Addr, Callers, GroupOp, Machine, Operations, Port, Side, Slot, Tag, Value, ope_ext_lit};

/// Step 5: `net::codegen::generate_flat_fn`'s output for every definition in the runtime programs
/// corpus (`build.rs`), one function per definition. Generated, not hand-written — if any
/// definition's `Flat` plan produces invalid Rust, `cargo build` fails right here, which is itself
/// a corpus-wide check on the generator. `gen_fib_fib_n` is the one `generated::tests` runs as a
/// real oracle, the same way step 4 did for the fused path.
pub mod flat {
    #![allow(clippy::all, non_snake_case, unused_variables)]
    include!(concat!(env!("OUT_DIR"), "/generated_flat.rs"));
}

/// Step 6: `net::codegen::generate_fused_fn`'s output, one function per `(definition, shape)`
/// across the same corpus — the counterpart to `flat` for calls that fuse.
pub mod fused {
    #![allow(clippy::all, non_snake_case, unused_variables)]
    include!(concat!(env!("OUT_DIR"), "/generated_fused.rs"));
}

/// Step 7: `net::codegen::generate_dispatch_fn`'s output, one `try_ref_{prog}` function per corpus
/// program, each covering every one of that program's definitions via `flat`/`fused` above. This
/// is the same shape `host --emit-rs` generates for a compiled `.sexpr` program; keeping a copy
/// here, built against the `.ic` corpus, is this crate's own oracle for the mechanism (see
/// `generated::tests::generated_dispatch_matches_the_interpreter_on_fib30`), independent of host.
pub mod dispatch {
    #![allow(clippy::all, non_snake_case, unused_variables)]
    include!(concat!(env!("OUT_DIR"), "/generated_dispatch.rs"));
}

/// `callers[0]` and `callers[1]` are the caller's two pattern-node ports (as `bind_call` would
/// fill them for this shape): `callers[0]` is the outer `(n (* r))` pair, `callers[1]` the inner
/// `(* r)` pair. Frees both once their aux ports are read, as the real fused expansion does.
///
/// Writes each of the six fresh nodes' slots with its final value in one pass, rather than
/// mirroring `expand_fused`'s two-pass walk (fill slots, then resolve redexes). The generic walk
/// needs two passes because it doesn't know a wire's far end until the redex loop finds it; this
/// function, specialized to one definition, already knows every far end at write time — nothing
/// here ever reads a slot this function itself wrote, so order doesn't matter beyond the forwarding
/// rule for the *caller's* slots. That matters for more than style: single-threaded "half" wires
/// are a slot holding a VAR to itself, resolved in place later, but the multithreaded runtime has
/// no such trick — a wire there is a separately allocated cell (`Machine::wire` allocates one).
/// Writing a self-referencing `Port::var(slot)` by hand, as a first attempt here did, is silently
/// wrong on that runtime: `cargo test` caught it as an `ill-typed pair` panic, not a wrong answer.
pub fn fib_n_fused<M: Machine>(m: &mut M, callers: &Callers) {
    let sub = Operations::Sub.code();
    let add = Operations::Group(GroupOp::Add).code();
    let era = Port::new(Tag::Era, 0, 0);

    // Allocate the six nodes the template always needs (the DUP, two `.SB`s, two tables, the
    // `.AD`). Indices match the template's node numbers (2 through 7) for readability against the
    // dump; nothing reads addrs[0] or addrs[1], since those two fuse with the caller.
    let mut addrs = [Addr(0); 8];
    for a in &mut addrs[2..8] {
        *a = m.alloc();
    }
    let slot = |i: usize, side: Side| Slot::new(addrs[i], side);
    let ope = |code: u32, lit: bool, addr: u32| Port::new(Tag::Ope, ope_ext_lit(code, 0, lit), addr);

    // Read the caller's three argument slots up front; none of this function's own writes touch
    // the caller's nodes, so the forwarding rule's "just before" has no earlier write to race.
    let n = m.get_aux(callers[0], Side::L);
    let out = m.get_aux(callers[1], Side::R);
    let env = m.get_aux(callers[1], Side::L);

    m.set_aux(slot(2, Side::L), ope(sub, true, addrs[3].0)); // n ~ {n0 n1}; n0 ~ $(.SB #1u p)
    m.set_aux(slot(2, Side::R), ope(sub, true, addrs[4].0)); // n1 ~ $(.SB #2u q)
    m.set_aux(slot(3, Side::L), Port::val(Value::u32(1))); // .SB literal #1u
    m.set_aux(slot(3, Side::R), swi_fib(addrs[5].0)); // p ~ ?[@fib_0 @fib_1 @fib_n](* a)
    m.set_aux(slot(4, Side::L), Port::val(Value::u32(2))); // .SB literal #2u
    m.set_aux(slot(4, Side::R), swi_fib(addrs[6].0)); // q ~ ?[@fib_0 @fib_1 @fib_n](* b)
    m.set_aux(slot(5, Side::L), era); // table's `*`
    m.set_aux(slot(5, Side::R), ope(add, false, addrs[7].0)); // a ~ $(.AD b r)
    m.set_aux(slot(6, Side::L), era); // table's `*`
    // Both ends are freshly allocated slots (node 6's b feeds node 7's .AD directly): a genuine
    // wire, not a slot-fill, so it goes through `Machine::wire` (correct on both runtimes).
    m.wire(slot(6, Side::R), slot(7, Side::L));

    m.link(n, Port::comb(1, 0, addrs[2].0)); // n meets the fresh DUP
    m.attach(slot(7, Side::R), out); // node 7's result is the call's own result
    // The template's own `*` at node 1's L side (the env slot `env_era` marks) meets whatever the
    // caller's node 1 L side holds there — also `*`, since `dispatch` built it that way, so this is
    // a real Era-meets-Era interaction, not a no-op (`CLAUDE.md`, the "ERA-meets-leaf" ordering
    // note). Forgetting this step undercounts interactions; missed on the first pass here too.
    m.link(era, env);

    m.fused().calls += 2;
    m.free(callers[0]);
    m.free(callers[1]);
}

// The `?[@fib_0 @fib_1 @fib_n]` table: `env_era` set, since every branch uses only its own fields
// (`Table::empty_env`) — the same table both `.SB` results dispatch through.
fn swi_fib(addr: u32) -> Port {
    let ext = crate::net::TableRef { table: 0, children: 0, env_era: true }.ext();
    Port::new(Tag::Swi, ext, addr)
}

#[cfg(test)]
mod tests {
    use crate::generated::dispatch;
    use crate::multithread::Runtime;
    use crate::net::Tracer;
    use crate::singlethread::{Heap, boot, reduce, reduce_with};
    use crate::syntax::load_str;

    struct Count(u64);
    impl Tracer for Count {
        fn interaction(&mut self, _: crate::net::Port, _: crate::net::Port) {
            self.0 += 1;
        }
    }

    // Oracle for step 4: `fib_n_fused` must give the same result and the same interaction count
    // as the interpreter (proposal §6, constraints 1-2), on both runtimes, at a size big enough to
    // exercise the fused path millions of times (fib(30), 2,692,537 calls in the default corpus —
    // `research/straight-line-calls-flat.md`).
    #[test]
    fn matches_the_interpreter_on_fib30() {
        let src = include_str!("../programs/fib.ic").replace("#10u", "#30u");
        let program = load_str(&src).unwrap();
        let main = program.id("main").unwrap();
        let fib_n = program.id("fib_n").unwrap();

        let (mut plain, plain_out) = boot(&program.book, main);
        let mut plain_count = Count(0);
        reduce(&mut plain, &program.book, &mut plain_count);
        let plain_result = program.readback(&plain, plain.heap.get(plain_out));

        let (mut net, out) = boot(&program.book, main);
        net.test_generated_fib_n = Some(fib_n);
        let mut gen_count = Count(0);
        reduce(&mut net, &program.book, &mut gen_count);
        let gen_result = program.readback(&net, net.heap.get(out));

        assert_eq!(gen_result, plain_result, "generated code must give the same answer");
        assert_eq!(gen_count.0, plain_count.0, "and the same interaction count (A1)");

        let mut rt = Runtime::new(&program.book, 1 << 20);
        rt.test_generated_fib_n = Some(fib_n);
        let mt_count = rt.run(main, 4);
        let mt_result = program.readback(&rt, rt.result());
        assert_eq!(mt_result, plain_result, "and the multithreaded runtime too");
        assert_eq!(mt_count, plain_count.0, "ST and MT must still agree with generated code in (A1)");
    }

    // Oracle for step 5: `flat::gen_fib_fib_n`, generated from `NativeDef::flat`, must match the
    // interpreter the same way step 4's hand-written `fib_n_fused` did — but for the *unfused*
    // path, so fusion is turned off here, which sends every call (not just @fib_n's) through
    // `expand_flat`/`gen_fib_fib_n`'s branch, the same `--no-fuse calls` mode the corpus bench
    // already exercises. The reference run also disables fusion, so this isn't comparing two
    // different programs — only "generated vs. interpreted," with fusion held constant.
    #[test]
    fn generated_flat_matches_the_interpreter_on_fib30() {
        let src = include_str!("../programs/fib.ic").replace("#10u", "#30u");
        let program = load_str(&src).unwrap();
        let main = program.id("main").unwrap();
        let fib_n = program.id("fib_n").unwrap();

        let (mut plain, plain_out) = boot(&program.book, main);
        plain.fusion.calls = false;
        let mut plain_count = Count(0);
        reduce(&mut plain, &program.book, &mut plain_count);
        let plain_result = program.readback(&plain, plain.heap.get(plain_out));

        let (mut net, out) = boot(&program.book, main);
        net.fusion.calls = false;
        net.test_generated_fib_n = Some(fib_n);
        let mut gen_count = Count(0);
        reduce(&mut net, &program.book, &mut gen_count);
        let gen_result = program.readback(&net, net.heap.get(out));

        assert_eq!(gen_result, plain_result, "generated flat code must give the same answer");
        assert_eq!(gen_count.0, plain_count.0, "and the same interaction count (A1)");

        let mut rt = Runtime::new(&program.book, 1 << 20);
        rt.fusion.calls = false;
        rt.test_generated_fib_n = Some(fib_n);
        let mt_count = rt.run(main, 4);
        let mt_result = program.readback(&rt, rt.result());
        assert_eq!(mt_result, plain_result, "and the multithreaded runtime too");
        assert_eq!(mt_count, plain_count.0, "ST and MT must still agree with generated code in (A1)");
    }

    // Oracle for step 6: `fused::gen_fib_fib_n_shape1`, generated from `NativeDef::fused[1]`, must
    // match the interpreter with fusion *on* (the default) — the case that matters most, since most
    // calls fuse. Unlike step 5's test, this doesn't need to disable anything: @fib_n's calls
    // already take the fully-fused shape by construction (`dispatch`'s default branch).
    #[test]
    fn generated_fused_matches_the_interpreter_on_fib30() {
        let src = include_str!("../programs/fib.ic").replace("#10u", "#30u");
        let program = load_str(&src).unwrap();
        let main = program.id("main").unwrap();
        let fib_n = program.id("fib_n").unwrap();

        let (mut plain, plain_out) = boot(&program.book, main);
        let mut plain_count = Count(0);
        reduce(&mut plain, &program.book, &mut plain_count);
        let plain_result = program.readback(&plain, plain.heap.get(plain_out));

        let (mut net, out) = boot(&program.book, main);
        net.test_generated_fused = Some(fib_n);
        let mut gen_count = Count(0);
        reduce(&mut net, &program.book, &mut gen_count);
        let gen_result = program.readback(&net, net.heap.get(out));

        assert_eq!(gen_result, plain_result, "generated fused code must give the same answer");
        assert_eq!(gen_count.0, plain_count.0, "and the same interaction count (A1)");

        let mut rt = Runtime::new(&program.book, 1 << 20);
        rt.test_generated_fused = Some(fib_n);
        let mt_count = rt.run(main, 4);
        let mt_result = program.readback(&rt, rt.result());
        assert_eq!(mt_result, plain_result, "and the multithreaded runtime too");
        assert_eq!(mt_count, plain_count.0, "ST and MT must still agree with generated code in (A1)");
    }

    // Oracle for step 7: `reduce_with` plus `dispatch::try_ref_fib` must match plain `reduce` on
    // the *whole* program — every call to `@fib_0`, `@fib_1` and `@fib_n` goes through generated
    // code (`net::try_generated` picks flat vs. fused per call the same way `Machine::expand`
    // does), not just the one definition steps 4-6 isolated by hand with a test-only field. This is
    // the mechanism `host --emit-rs` hands to a generated crate's own `main`; single-threaded only
    // (`runtime-notes.md`/`CLAUDE.md`: the single-threaded runtime is the reference, and `host`'s
    // existing console driver already runs single-threaded only, so `--emit-rs` matches that).
    #[test]
    fn generated_dispatch_matches_the_interpreter_on_fib30() {
        let src = include_str!("../programs/fib.ic").replace("#10u", "#30u");
        let program = load_str(&src).unwrap();
        let main = program.id("main").unwrap();

        let (mut plain, plain_out) = boot(&program.book, main);
        let mut plain_count = Count(0);
        reduce(&mut plain, &program.book, &mut plain_count);
        let plain_result = program.readback(&plain, plain.heap.get(plain_out));

        let (mut net, out) = boot(&program.book, main);
        let mut gen_count = Count(0);
        reduce_with(&mut net, &program.book, &mut gen_count, dispatch::try_ref_fib);
        let gen_result = program.readback(&net, net.heap.get(out));

        assert_eq!(gen_result, plain_result, "generated dispatch must give the same answer");
        assert_eq!(gen_count.0, plain_count.0, "and the same interaction count (A1)");
    }

    // Step 8: the equivalence test across the whole corpus, both runtimes, proposal §6 constraints
    // 1-2 (same result, interaction count and `Fused` counts, on both runtimes) and 4 (`nothing_leaks`
    // on generated code too). One test per program so a failure names which one broke; each program's
    // own default size (as checked into `runtime/programs/*.ic`), not a stress size — step 9 measures.
    //
    // The multithreaded half needs `Runtime::try_ref`, new for this step: `work`'s loop gives it
    // first chance at a REF-headed redex before `interact`, mirroring `singlethread::reduce_with`
    // exactly. `pub(crate)` (not part of `host --emit-rs`'s contract, which step 7 scoped to the
    // single-threaded runtime only), set with a bare path to a generated `try_ref_*` function —
    // the compiler infers `M = Worker` from the field's own type, so no turbofish names `Worker`
    // anywhere outside `multithread.rs`.
    macro_rules! corpus_equivalence_test {
        ($name:ident, $prog:literal, $try_ref:ident) => {
            #[test]
            fn $name() {
                // Plain (non-generic) wrappers, one per runtime's concrete `Machine` type, each
                // fixed to one program's dispatch. A *generic* fn item instantiated at a lifetime-
                // carrying type like `Worker<'a>` fixes one concrete `'a` (there's no way to turbofish
                // "for all `'a`"), which doesn't coerce to the `for<'a> fn(&mut Worker<'a>, ...)` the
                // `try_ref` fields expect; an ordinary top-level `fn` with `Worker<'_>` in its own
                // signature *is* properly lifetime-polymorphic, the usual rule for any non-generic fn
                // item, so wrapping one call in a plain `fn` sidesteps the whole issue.
                fn st_dispatch(
                    m: &mut crate::singlethread::Net<crate::singlethread::VecHeap>,
                    book: &crate::net::Book,
                    a: crate::net::Port,
                    b: crate::net::Port,
                ) -> bool {
                    dispatch::$try_ref(m, book, a, b)
                }
                fn mt_dispatch(
                    m: &mut crate::multithread::Worker<'_>,
                    book: &crate::net::Book,
                    a: crate::net::Port,
                    b: crate::net::Port,
                ) -> bool {
                    dispatch::$try_ref(m, book, a, b)
                }

                let src = include_str!(concat!("../programs/", $prog, ".ic"));
                let program = load_str(src).unwrap();
                let main = program.id("main").unwrap();

                let (mut plain, plain_out) = boot(&program.book, main);
                let mut plain_count = Count(0);
                reduce(&mut plain, &program.book, &mut plain_count);
                let plain_result = program.readback(&plain, plain.heap.get(plain_out));

                let (mut net, out) = boot(&program.book, main);
                let mut gen_count = Count(0);
                reduce_with(&mut net, &program.book, &mut gen_count, st_dispatch);
                let gen_result = program.readback(&net, net.heap.get(out));
                assert_eq!(gen_result, plain_result, concat!($prog, ": ST generated result"));
                assert_eq!(gen_count.0, plain_count.0, concat!($prog, ": ST generated interaction count (A1)"));
                assert_eq!(net.fused, plain.fused, concat!($prog, ": ST generated Fused counts"));
                assert_eq!(net.heap.live(), plain.heap.live(), concat!($prog, ": ST generated nothing_leaks"));

                let mut rt = Runtime::new(&program.book, 1 << 20);
                rt.try_ref = Some(mt_dispatch);
                let mt_count = rt.run(main, 4);
                let mt_result = program.readback(&rt, rt.result());
                assert_eq!(mt_result, plain_result, concat!($prog, ": MT generated result"));
                assert_eq!(mt_count, plain_count.0, concat!($prog, ": MT generated interaction count (A1)"));
                assert_eq!(rt.fused(), plain.fused, concat!($prog, ": MT generated Fused counts"));
                // The single-threaded heap also holds the probe node (`fusion_changes_nothing_but_work`).
                assert_eq!(rt.live_nodes() + 1, plain.heap.live() as i64, concat!($prog, ": MT generated nothing_leaks"));
            }
        };
    }

    corpus_equivalence_test!(generated_dispatch_equivalence_fib, "fib", try_ref_fib);
    corpus_equivalence_test!(generated_dispatch_equivalence_bep, "bep", try_ref_bep);
    corpus_equivalence_test!(generated_dispatch_equivalence_msort, "msort", try_ref_msort);
    corpus_equivalence_test!(generated_dispatch_equivalence_sieve, "sieve", try_ref_sieve);
    corpus_equivalence_test!(generated_dispatch_equivalence_alphabeta, "alphabeta", try_ref_alphabeta);
    corpus_equivalence_test!(generated_dispatch_equivalence_bs, "bs", try_ref_bs);
}
