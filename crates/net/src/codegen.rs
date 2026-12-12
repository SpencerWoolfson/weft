//! Generates Rust source for one definition's unfused expansion (`straight-line-calls.md` step 5).
//!
//! `generate_flat_fn` reads [`crate::native::Flat`] and emits a function generic over
//! `runtime::net::Machine`, in the same shape step 4's hand-written `fib_n_fused` proved: every
//! slot written once with its final value, no placeholder recomputed later. This crate doesn't
//! depend on `runtime` (that would invert the workspace's dependency order), so the generated text
//! names `Machine`, `Port`, `Tag`, `Side`, `Slot`, `Book` by whatever path the caller supplies
//! (`runtime::net::...` when included into that crate, as the test module does).
//!
//! Every slot is in exactly one of `nodes`/`constants`/`strings`/a `pairs` end/a `halves` end
//! (`native::tests::flat_plan_covers_every_slot_once` already checks this for every corpus
//! definition), so emitting one statement per slot, in any order, covers the whole template. A
//! "half" wire (one end in a fresh slot, the other at a redex side or the root) needs `Machine::open`
//! now and `Machine::link` later against whatever that wire's other end resolves to — recomputing
//! `Port::var(slot)` by hand at the later site, as a first attempt at the hand-written `fib_n_fused`
//! did, is correct on the single-threaded runtime and silently wrong on the multithreaded one.

use crate::Port;
use crate::native::{Caller, FusedPlan, NativeDef, Place, Step};
use std::collections::HashMap;
use std::fmt::Write;

/// `path` is the module path these names are reachable at from the generated code's call site,
/// e.g. `"runtime::net"` — the generated text writes `{path}::Port`, `{path}::Tag::Var`, and so on.
pub fn generate_flat_fn(fn_name: &str, path: &str, native: &NativeDef) -> String {
    let flat = &native.flat;
    let mut out = String::new();
    let _ = writeln!(
        out,
        "pub fn {fn_name}<M: {path}::Machine>(m: &mut M, book: &{path}::Book, other: {path}::Port) {{"
    );

    for i in 0..native.n_nodes {
        let _ = writeln!(out, "    let a{i} = m.alloc();");
    }

    for &(i, p) in &flat.nodes {
        let _ = writeln!(out, "    m.set_aux({}, {});", slot_expr(path, i), shift_expr(path, p));
    }
    for &(i, p) in &flat.constants {
        let _ = writeln!(out, "    m.set_aux({}, {});", slot_expr(path, i), port_literal(path, p));
    }
    for &(i, p) in &flat.strings {
        let _ = writeln!(
            out,
            "    m.set_aux({}, m.realize(book, {}));",
            slot_expr(path, i),
            port_literal(path, p)
        );
    }
    for &(_, a, b) in &flat.pairs {
        let _ = writeln!(out, "    m.wire({}, {});", slot_expr(path, a), slot_expr(path, b));
    }
    // One local binding per half wire, named by wire id; `redexes`/`root` look it up below.
    let mut opened = HashMap::new();
    for &(wire, slot) in &flat.halves {
        let name = format!("w{wire}");
        let _ = writeln!(out, "    let {name} = m.open({});", slot_expr(path, slot));
        opened.insert(wire, name);
    }

    for &(a, b) in &flat.redexes {
        let a = place_expr(path, &opened, a);
        let b = place_expr(path, &opened, b);
        let _ = writeln!(out, "    m.link({a}, {b});");
    }
    let root = place_expr(path, &opened, flat.root);
    let _ = writeln!(out, "    m.link({root}, other);");

    out.push_str("}\n");
    out
}

fn slot_expr(path: &str, i: u32) -> String {
    let side = if i.is_multiple_of(2) { "L" } else { "R" };
    format!("{path}::Slot::new(a{}, {path}::Side::{side})", i / 2)
}

// A leaf that names a template node: shift its payload to the node's real, allocated address.
fn shift_expr(path: &str, p: Port) -> String {
    if p.is_node() {
        format!("{path}::Port::new({path}::Tag::{:?}, {}, a{}.0)", p.tag(), p.ext(), p.payload())
    } else {
        port_literal(path, p) // ERA, VAL, REF never name a node
    }
}

// Any leaf as a literal `Port::new(tag, ext, payload)` — correct for every tag, since a port is
// exactly that triple; the caller picks `shift_expr` instead when the payload needs shifting.
fn port_literal(path: &str, p: Port) -> String {
    format!("{path}::Port::new({path}::Tag::{:?}, {}, {})", p.tag(), p.ext(), p.payload())
}

// `Place::Caller` never appears in a `Flat` plan (`Flat::build` never constructs it), only in a
// `FusedPlan`; handled here too; so both generators share one `place_expr`.
fn place_expr(path: &str, opened: &HashMap<u32, String>, p: Place) -> String {
    match p {
        Place::Node(p) => shift_expr(path, p),
        Place::Constant(p) => port_literal(path, p),
        Place::String(p) => format!("m.realize(book, {})", port_literal(path, p)),
        Place::Wire { wire, .. } => opened[&wire].clone(),
        Place::Caller(c) => caller_arg_expr(path, c),
    }
}

// Read a fused call's caller argument. Not hoisted into a local: the forwarding rule
// (`CLAUDE.md`, "Single-threaded wires") says a caller's aux slot is read only just before it is
// attached or linked, since an earlier statement in this same function can forward a new value
// into a dying slot — reading early, into a variable used later, would see the stale one instead.
fn caller_arg_expr(path: &str, c: Caller) -> String {
    format!("m.get_aux(callers[{}], {path}::Side::{:?})", c.node, c.side)
}

/// Generates one function per `(definition, shape)` from a [`crate::native::FusedPlan`] — the
/// counterpart to `generate_flat_fn` for calls that fuse. Only `plan.alloc`'s nodes are allocated
/// (a fused node's address, per `expand_fused`'s own comment, "is never read"); if this generator
/// ever did reference one by mistake, the missing `let a{t}` would fail to compile, so the
/// corpus-wide build in `runtime/build.rs` is itself a check against that, the same way it is for
/// `generate_flat_fn`.
pub fn generate_fused_fn(fn_name: &str, path: &str, plan: &FusedPlan) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "pub fn {fn_name}<M: {path}::Machine>(m: &mut M, book: &{path}::Book, callers: &{path}::Callers) {{"
    );

    for &t in &plan.alloc {
        let _ = writeln!(out, "    let a{t} = m.alloc();");
    }

    let mut opened = HashMap::new();
    for &step in &plan.steps {
        match step {
            Step::Leaf(i, p) => {
                let _ = writeln!(out, "    m.set_aux({}, {});", slot_expr(path, i), place_expr(path, &opened, p));
            }
            Step::Pair(_, a, b) => {
                let _ = writeln!(out, "    m.wire({}, {});", slot_expr(path, a), slot_expr(path, b));
            }
            Step::Half(wire, s) => {
                let name = format!("w{wire}");
                let _ = writeln!(out, "    let {name} = m.open({});", slot_expr(path, s));
                opened.insert(wire, name);
            }
            Step::Attach(i, c) => {
                let _ = writeln!(out, "    m.attach({}, {});", slot_expr(path, i), caller_arg_expr(path, c));
            }
        }
    }

    for &(a, b) in &plan.redexes {
        let a = place_expr(path, &opened, a);
        let b = place_expr(path, &opened, b);
        let _ = writeln!(out, "    m.link({a}, {b});");
    }
    for &(p, c) in &plan.leaves {
        let p = place_expr(path, &opened, p);
        let _ = writeln!(out, "    m.link({p}, {});", caller_arg_expr(path, c));
    }
    for &(c1, c2) in &plan.pairs {
        let _ = writeln!(out, "    m.link({}, {});", caller_arg_expr(path, c1), caller_arg_expr(path, c2));
    }

    if !plan.free.is_empty() {
        let _ = writeln!(out, "    m.fused().calls += {};", plan.free.len());
        for &i in &plan.free {
            let _ = writeln!(out, "    m.free(callers[{i}]);");
        }
    }

    out.push_str("}\n");
    out
}

/// Generates the `try_ref` function a `host --emit-rs` crate passes to `reduce_with`
/// (`plans/straight-line-calls.md` step 7). It wraps `{path}::try_generated` (which does the
/// `bind_call`/native lookup once, generically) with this program's own two match tables: `(id,
/// shape)` to a `generate_fused_fn` name, `id` to a `generate_flat_fn` name. `flat_names[id]` and
/// `fused_names[id][shape]` must be exactly the `fn_name`s those two generators were called with.
pub fn generate_dispatch_fn(fn_name: &str, path: &str, flat_names: &[String], fused_names: &[Vec<String>]) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "pub fn {fn_name}<M: {path}::Machine>(m: &mut M, book: &{path}::Book, a: {path}::Port, b: {path}::Port) -> bool {{"
    );
    let _ = writeln!(out, "    {path}::try_generated(m, book, a, b,");
    out.push_str("        |m, book, id, shape, callers| match (id, shape) {\n");
    for (id, shapes) in fused_names.iter().enumerate() {
        for (shape, name) in shapes.iter().enumerate() {
            let _ = writeln!(out, "            ({id}, {shape}) => {{ {name}(m, book, callers); true }}");
        }
    }
    out.push_str("            _ => false,\n        },\n");
    out.push_str("        |m, book, id, other| match id {\n");
    for (id, name) in flat_names.iter().enumerate() {
        let _ = writeln!(out, "            {id} => {{ {name}(m, book, other); true }}");
    }
    out.push_str("            _ => false,\n        })\n");
    out.push_str("}\n");
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::{assemble, parse};

    // A cheap structural check that doesn't need a compiler: one `m.alloc()` per template node,
    // one slot-writing statement (`set_aux`/`wire`/`open`) per entry in `nodes`/`constants`/
    // `strings`/`pairs`/`halves`, and one `m.link` per redex plus the root — for every definition
    // in the runtime programs corpus, not just `@fib_n`. Catches a generator regression (a
    // category silently dropped, or emitted twice) without a full `cargo build`.
    #[test]
    fn one_statement_per_slot_and_redex() {
        for src in [
            include_str!("../../runtime/programs/fib.ic"),
            include_str!("../../runtime/programs/msort.ic"),
            include_str!("../../runtime/programs/sieve.ic"),
            include_str!("../../runtime/programs/bep.ic"),
            include_str!("../../runtime/programs/alphabeta.ic"),
            include_str!("../../runtime/programs/bs.ic"),
        ] {
            let mut program = assemble(&parse(src).unwrap()).unwrap();
            program.book.compile_natives();
            for (i, native) in program.book.native.iter().enumerate() {
                let text = generate_flat_fn(&format!("gen_{i}"), "p", native);
                assert_eq!(
                    text.matches("m.alloc()").count(),
                    native.n_nodes,
                    "{}: wrong alloc count",
                    program.names[i]
                );
                let wants = native.flat.nodes.len()
                    + native.flat.constants.len()
                    + native.flat.strings.len()
                    + native.flat.pairs.len()
                    + native.flat.halves.len();
                let got = text.matches("m.set_aux(").count()
                    + text.matches("m.wire(").count()
                    + text.matches("m.open(").count();
                assert_eq!(got, wants, "{}: wrong slot-write count", program.names[i]);
                assert_eq!(
                    text.matches("m.link(").count(),
                    native.flat.redexes.len() + 1, // + the root
                    "{}: wrong link count",
                    program.names[i]
                );
            }
        }
    }

    // Step 6's counterpart: one `m.alloc()` per `plan.alloc` entry, one slot-writing statement
    // (`set_aux`/`wire`/`open`/`attach`) per `plan.steps` entry, one `m.link` per redex plus every
    // `leaves`/`pairs` entry, one `m.free` per `plan.free` entry — for every `(definition, shape)`
    // in the corpus.
    #[test]
    fn one_statement_per_fused_step_and_link() {
        for src in [
            include_str!("../../runtime/programs/fib.ic"),
            include_str!("../../runtime/programs/msort.ic"),
            include_str!("../../runtime/programs/sieve.ic"),
            include_str!("../../runtime/programs/bep.ic"),
            include_str!("../../runtime/programs/alphabeta.ic"),
            include_str!("../../runtime/programs/bs.ic"),
        ] {
            let mut program = assemble(&parse(src).unwrap()).unwrap();
            program.book.compile_natives();
            for (i, native) in program.book.native.iter().enumerate() {
                for (k, plan) in native.fused.iter().enumerate() {
                    let text = generate_fused_fn(&format!("gen_{i}_{k}"), "p", plan);
                    let label = format!("{} shape {k}", program.names[i]);
                    assert_eq!(text.matches("m.alloc()").count(), plan.alloc.len(), "{label}: wrong alloc count");
                    let got = text.matches("m.set_aux(").count()
                        + text.matches("m.wire(").count()
                        + text.matches("m.open(").count()
                        + text.matches("m.attach(").count();
                    assert_eq!(got, plan.steps.len(), "{label}: wrong step count");
                    assert_eq!(
                        text.matches("m.link(").count(),
                        plan.redexes.len() + plan.leaves.len() + plan.pairs.len(),
                        "{label}: wrong link count"
                    );
                    assert_eq!(text.matches("m.free(").count(), plan.free.len(), "{label}: wrong free count");
                }
            }
        }
    }

    // One `(id, shape) => ...` arm per `(definition, shape)` and one `id => ...` arm per
    // definition, for every program in the corpus, mirroring the two structural tests above.
    #[test]
    fn one_dispatch_arm_per_definition_and_shape() {
        for src in [
            include_str!("../../runtime/programs/fib.ic"),
            include_str!("../../runtime/programs/msort.ic"),
            include_str!("../../runtime/programs/sieve.ic"),
            include_str!("../../runtime/programs/bep.ic"),
            include_str!("../../runtime/programs/alphabeta.ic"),
            include_str!("../../runtime/programs/bs.ic"),
        ] {
            let mut program = assemble(&parse(src).unwrap()).unwrap();
            program.book.compile_natives();
            let flat_names: Vec<String> =
                (0..program.book.native.len()).map(|i| format!("gen_{i}")).collect();
            let fused_names: Vec<Vec<String>> = program
                .book
                .native
                .iter()
                .enumerate()
                .map(|(i, native)| (0..native.fused.len()).map(|k| format!("gen_{i}_{k}")).collect())
                .collect();
            let text = generate_dispatch_fn("try_ref", "p", &flat_names, &fused_names);
            let shapes: usize = program.book.native.iter().map(|n| n.fused.len()).sum();
            assert_eq!(
                text.matches(" => { gen_").count(),
                program.book.native.len() + shapes,
                "wrong dispatch arm count"
            );
        }
    }
}
