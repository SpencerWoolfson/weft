//! `--trace`: a record of a run, round by round, as JSON, for the diagrams, the interactive page
//! and the animations (`work/docs-and-outreach.md` §3). Each picture draws a real run of a real
//! program, so none can drift from what the runtime does.
//!
//! A run is cut into **rounds**. A round fires every redex that is ready at its start
//! (`singlethread::step_round`); those share no nodes, so a machine with a core per redex would
//! fire them all at once. Before each round the trace records the whole net: its nodes, its wires,
//! and which wires are redexes about to fire. A round's width is the program's parallelism at that
//! moment, and the number of rounds is its time on unlimited cores.
//!
//! The format, version 1:
//!
//! ```text
//! { "format": "weft-trace", "version": 1,
//!   "rounds": [ { "live": 5,
//!                 "nodes": [ { "id": "n3", "kind": "con", "label": "" }, … ],
//!                 "wires": [ { "a": ["n3", "p"], "b": ["root", "p"], "rule": "annihilate" }, … ] },
//!               … ],
//!   "result": "#6u", "interactions": 12 }
//! ```
//!
//! - A node's `id` is `root`, `n` and a heap address for an agent, or `v` and a number for a leaf
//!   (a number, a reference or an eraser), numbered afresh in each round.
//! - `kind` is `con`, `dup`, `ctor`, `op`, `switch`, `num`, `ref` or `erase`. `label` is the dup
//!   level, the constructor tag, the operation, the number or the definition's name.
//! - A wire joins two ports. A port is a node id and `p` (principal), `l` or `r` (the two aux ports).
//!   A wire with a `rule` is a redex: two principal ports, which fire in this round.
//!
//! **Node ids are heap addresses, and the heap reuses freed addresses,** so the same id in two
//! rounds can be two different nodes. A renderer that animates between rounds can't rely on ids to
//! say "this node moved"; a later version could record allocations and frees to fix that.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write;

use crate::net::{
    Addr, Kind, NoTrace, Operations, Port, Rule, Side, Slot, Tag, TableRef, ctor_tag, is_ctor_label, label, ope_code, ope_imm,
    ope_imm_value, ope_stage,
};
use crate::singlethread::{Heap, Net, boot, step_round};
use crate::syntax::Program;

/// A traced run stops with an error past this many rounds, or when the net grows past this many
/// nodes: a trace is for pictures, and a picture of a bigger net can't be read.
pub const MAX_ROUNDS: usize = 2_000;
pub const MAX_NODES: usize = 2_000;

/// A port in the trace: a node's id and which of its ports.
type End = (String, &'static str);

/// One round: the net before it fires.
pub struct Round {
    pub live: usize,
    /// (id, kind, label)
    pub nodes: Vec<(String, &'static str, String)>,
    /// (one end, other end, the rule if it's a redex)
    pub wires: Vec<(End, End, Option<Rule>)>,
}

pub struct Trace {
    pub rounds: Vec<Round>,
    pub result: String,
    pub interactions: u64,
}

/// Run `main` round by round, recording the net before each round and once at the end.
pub fn trace(program: &Program, main: u32) -> Result<Trace, String> {
    let (mut net, out) = boot(&program.book, main);
    let mut rounds = Vec::new();
    let mut interactions = 0;
    loop {
        if net.heap.live() > MAX_NODES {
            return Err(format!("the net grew past {MAX_NODES} nodes; trace a smaller program"));
        }
        rounds.push(snapshot(&net, out, &program.names));
        if rounds.len() > MAX_ROUNDS {
            return Err(format!("the run took more than {MAX_ROUNDS} rounds; trace a smaller program"));
        }
        let fired = step_round(&mut net, &program.book, &mut NoTrace);
        if fired == 0 {
            break;
        }
        interactions += fired as u64;
    }
    // The last round recorded is the normal form: the net with no redexes left.
    let result = program.readback(&net, net.heap.get(out));
    Ok(Trace { rounds, result, interactions })
}

// The whole net reachable from the root and the redexes.
//
// Where each connection is stored: a node's aux slot holds the port at the other end of its wire.
// That is a node's principal port (an agent's tag and address), a leaf (a number, reference or
// eraser, stored in place, with no node of its own), or a VAR naming the slot at the other end
// when two aux ports are joined. So every agent is found through the one port that points at its
// principal, and its aux slots lead on to the rest.
//
// One exception: an arithmetic OPE in stage 1 has its first operand and waits at its principal for
// the second. Its aux L is then storage, not a port: it holds the operand, or, when the operand is
// small enough to be packed into the node's ext (node-layout 2b), a stale VAR that may point into
// memory freed and reused since. Following that VAR would draw nodes that aren't there. So an
// agent's aux slots are walked only once its kind is known, from the port at its principal, and
// the operand goes in the label instead: `Add 3`. A native operation's (an array's) aux L holds
// real parked nodes, so those are walked.
fn snapshot<H: Heap>(net: &Net<H>, out: Slot, names: &[String]) -> Round {
    let mut s = Snapshot {
        net,
        out,
        names,
        nodes: Vec::new(),
        wires: Vec::new(),
        found: HashSet::new(),
        named: HashMap::new(),
        pairs: BTreeSet::new(),
        todo: Vec::new(),
        leaves: 0,
    };
    s.nodes.push(("root".into(), "root", String::new()));
    s.connect(("root".into(), "p"), net.heap.get(out), out);
    for (a, b) in net.redexes.ordered() {
        let ea = s.principal(a);
        let eb = s.principal(b);
        s.wires.push((ea, eb, Some(Rule::of(a, b))));
    }
    // `todo` holds agents found whose kind is known; `waiting`, agents reached through an aux port
    // whose principal hasn't been found yet. Its holder may be further on, so keep walking the rest.
    let mut waiting: Vec<u32> = Vec::new();
    loop {
        while let Some(addr) = s.todo.pop() {
            match s.named.get(&addr) {
                Some(&p) => s.aux_slots(addr, Some(p)),
                None => waiting.push(addr),
            }
        }
        let (ready, still): (Vec<u32>, Vec<u32>) = waiting.iter().partition(|a| s.named.contains_key(a));
        waiting = still;
        if !ready.is_empty() {
            s.todo = ready;
        } else if let Some(addr) = waiting.pop() {
            // Only nodes whose principal is reached through nothing but their own aux ports are
            // left. Walk one with its kind unknown. A waiting OPE in such a loop would need its own
            // result to get its second operand, which a program that finishes doesn't build.
            s.aux_slots(addr, None);
        } else {
            break;
        }
    }
    debug_assert!(s.found.iter().all(|a| s.named.contains_key(a)), "an agent whose principal port wasn't found");
    Round { live: net.heap.live(), nodes: s.nodes, wires: s.wires }
}

struct Snapshot<'a, H: Heap> {
    net: &'a Net<H>,
    out: Slot,
    names: &'a [String],
    nodes: Vec<(String, &'static str, String)>,
    wires: Vec<(End, End, Option<Rule>)>,
    /// Agents found, through their principal or an aux port, by address.
    found: HashSet<u32>,
    /// Agents added to `nodes`, with the port at their principal, which says their kind.
    named: HashMap<u32, Port>,
    /// Aux-to-aux wires already added, as the smaller slot then the larger, so each is added once
    /// though both of its ends lead to it.
    pairs: BTreeSet<(u64, u64)>,
    todo: Vec<u32>,
    leaves: usize,
}

impl<H: Heap> Snapshot<'_, H> {
    // The principal port of whatever `p` is: an agent (added if new) or a fresh leaf node.
    fn principal(&mut self, p: Port) -> End {
        if p.is_node() {
            let addr = p.addr().0;
            if self.named.insert(addr, p).is_none() {
                let (kind, text) = self.agent(addr, p);
                self.nodes.push((format!("n{addr}"), kind, text));
            }
            self.find(addr);
            (format!("n{addr}"), "p")
        } else {
            let id = format!("v{}", self.leaves);
            self.leaves += 1;
            self.nodes.push((id.clone(), leaf_kind(p), leaf_label(p, self.names)));
            (id, "p")
        }
    }

    // An agent's kind and label, from the port at its principal.
    fn agent(&self, addr: u32, p: Port) -> (&'static str, String) {
        let (kind, mut text) = agent(p);
        if waits_with_operand(p) {
            let operand = if ope_imm(p.ext()) {
                Some(ope_imm_value(p.ext()))
            } else {
                let x = self.net.heap.get(Slot::new(Addr(addr), Side::L));
                (x.tag() == Tag::Val).then(|| x.value())
            };
            if let Some(v) = operand {
                text = format!("{text} {}", leaf_label(Port::val(v), self.names));
            }
        }
        (kind, text)
    }

    // Queue an agent's aux slots, once.
    fn find(&mut self, addr: u32) {
        if self.found.insert(addr) {
            self.todo.push(addr);
        }
    }

    // The wires at an agent's aux ports. `p` is the port at its principal, if found.
    fn aux_slots(&mut self, addr: u32, p: Option<Port>) {
        for (side, name) in [(Side::L, "l"), (Side::R, "r")] {
            if side == Side::L && p.is_some_and(waits_with_operand) {
                continue;
            }
            let slot = Slot::new(Addr(addr), side);
            self.connect((format!("n{addr}"), name), self.net.heap.get(slot), slot);
        }
    }

    // A wire from `from`, whose slot `slot` holds `p`.
    fn connect(&mut self, from: End, p: Port, slot: Slot) {
        if p.tag() != Tag::Var {
            let to = self.principal(p);
            self.wires.push((from, to, None));
            return;
        }
        // Two aux ports, or an aux port and the root, joined. Between interactions each end of
        // such a wire names the other's slot (CLAUDE.md, "Single-threaded wires").
        let other = p.slot();
        debug_assert!(
            other == self.out || self.net.heap.get(other) == Port::var(slot),
            "a wire whose far end doesn't point back"
        );
        if !self.pairs.insert((slot.0.min(other.0), slot.0.max(other.0))) {
            return;
        }
        let to: End = if other == self.out {
            ("root".into(), "p")
        } else {
            let addr = (other.0 / 2) as u32;
            self.find(addr);
            (format!("n{addr}"), if other.0.is_multiple_of(2) { "l" } else { "r" })
        };
        self.wires.push((from, to, None));
    }
}

// An arithmetic OPE in stage 1: its aux L stores the first operand (see `snapshot`).
fn waits_with_operand(p: Port) -> bool {
    p.tag() == Tag::Ope && ope_stage(p.ext()) >= 1 && !Operations::from_code(ope_code(p.ext())).is_native()
}

fn agent(p: Port) -> (&'static str, String) {
    match p.tag() {
        Tag::Comb => {
            let l = label(p.ext());
            if l == 0 {
                ("con", String::new())
            } else if is_ctor_label(l) {
                ("ctor", ctor_tag(l).to_string())
            } else {
                ("dup", l.to_string())
            }
        }
        Tag::Ope => (
            "op",
            match Operations::from_code(ope_code(p.ext())) {
                // `Group(Add)` as `Add`: the grouping is for the runtime, not the picture.
                Operations::Group(g) => format!("{g:?}"),
                op => format!("{op:?}"),
            },
        ),
        Tag::Swi => ("switch", TableRef::from_ext(p.ext()).table.to_string()),
        _ => unreachable!("not an agent: {p:?}"),
    }
}

fn leaf_kind(p: Port) -> &'static str {
    match p.tag() {
        Tag::Val => "num",
        Tag::Ref => "ref",
        _ => "erase",
    }
}

fn leaf_label(p: Port, names: &[String]) -> String {
    match p.tag() {
        Tag::Ref => names.get(p.payload() as usize).cloned().unwrap_or_else(|| p.payload().to_string()),
        Tag::Val => {
            let v = p.value();
            match v.kind {
                Kind::I32 => (v.bits as i32).to_string(),
                Kind::U32 => v.bits.to_string(),
                Kind::Bool => (v.bits != 0).to_string(),
                Kind::Handle => format!("h{}", v.bits),
                Kind::String => format!("s{}", v.bits),
            }
        }
        _ => String::new(),
    }
}

impl Trace {
    /// The trace as JSON, in the format of the module documentation. Written by hand rather than
    /// with serde, to keep the runtime free of dependencies it would use only here.
    pub fn to_json(&self) -> String {
        let mut j = String::from("{\"format\":\"weft-trace\",\"version\":1,\"rounds\":[");
        for (i, round) in self.rounds.iter().enumerate() {
            if i > 0 {
                j.push(',');
            }
            // `write!` into a String can't fail, so its Result is safe to ignore with `let _`.
            let _ = write!(j, "\n{{\"live\":{},\"nodes\":[", round.live);
            for (k, (id, kind, text)) in round.nodes.iter().enumerate() {
                if k > 0 {
                    j.push(',');
                }
                let _ = write!(j, "{{\"id\":{},\"kind\":\"{kind}\",\"label\":{}}}", string(id), string(text));
            }
            j.push_str("],\"wires\":[");
            for (k, (a, b, rule)) in round.wires.iter().enumerate() {
                if k > 0 {
                    j.push(',');
                }
                let _ = write!(j, "{{\"a\":[{},\"{}\"],\"b\":[{},\"{}\"]", string(&a.0), a.1, string(&b.0), b.1);
                if let Some(rule) = rule {
                    let _ = write!(j, ",\"rule\":\"{}\"", format!("{rule:?}").to_lowercase());
                }
                j.push('}');
            }
            j.push_str("]}");
        }
        let _ = write!(j, "\n],\"result\":{},\"interactions\":{}}}\n", string(&self.result), self.interactions);
        j
    }
}

// A JSON string literal: quotes, with `"`, `\` and control characters escaped.
fn string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::load_str;

    fn run(src: &str) -> Trace {
        let program = load_str(src).unwrap();
        trace(&program, program.id("main").unwrap()).unwrap()
    }

    #[test]
    fn one_annihilation() {
        // (a a) ~ (#7 out): one round with one redex, then the normal form.
        let t = run("@main = out & (a a) ~ (#7 out)");
        assert_eq!(t.rounds.len(), 2);
        assert_eq!(t.interactions, 1);
        assert_eq!(t.result, "#7");
        let first = &t.rounds[0];
        let redexes: Vec<_> = first.wires.iter().filter(|w| w.2.is_some()).collect();
        assert_eq!(redexes.len(), 1);
        assert_eq!(redexes[0].2, Some(Rule::Annihilate));
        // Two CONs, the number 7 and the root.
        let kinds: Vec<_> = first.nodes.iter().map(|n| n.1).collect();
        assert_eq!(kinds.iter().filter(|&&k| k == "con").count(), 2);
        assert!(kinds.contains(&"num") && kinds.contains(&"root"));
        // `a a` joins the two aux ports of one CON: one aux-to-aux wire, added once.
        let aux: Vec<_> = first.wires.iter().filter(|w| w.0.1 != "p" && w.1.1 != "p").collect();
        assert_eq!(aux.len(), 1);
        // The normal form is the root holding 7.
        let last = &t.rounds[1];
        assert!(last.wires.iter().all(|w| w.2.is_none()));
    }

    #[test]
    fn independent_redexes_share_a_round() {
        // Two separate annihilations are ready at the start, so they fire in the same round.
        let t = run("@main = (x y) & (a a) ~ (#1 x) & (b b) ~ (#2 y)");
        assert_eq!(t.rounds[0].wires.iter().filter(|w| w.2.is_some()).count(), 2);
        assert_eq!(t.rounds.len(), 2);
        assert_eq!(t.interactions, 2);
    }

    #[test]
    fn rounds_agree_with_the_ordinary_run() {
        // Firing by rounds changes only the order, so the result and the count are the same.
        let src = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/programs/fib.ic")).unwrap();
        let src = src.replace("#10u ~", "#6u ~");
        let program = load_str(&src).unwrap();
        let main = program.id("main").unwrap();
        let t = trace(&program, main).unwrap();
        let (mut net, out) = boot(&program.book, main);
        let mut stats = crate::stats::Stats::default();
        crate::singlethread::reduce(&mut net, &program.book, &mut stats);
        assert_eq!(t.result, program.readback(&net, net.heap.get(out)));
        assert_eq!(t.interactions, stats.total());
        // Every live node is drawn: the agents, plus the probe node whose slot is the root.
        for round in &t.rounds {
            let agents = round.nodes.iter().filter(|n| n.0.starts_with('n')).count();
            assert_eq!(agents + 1, round.live);
            let mut ports = HashSet::new();
            for (a, b, _) in &round.wires {
                assert!(ports.insert(a.clone()) && ports.insert(b.clone()), "a port with two wires: {a:?} {b:?}");
            }
        }
    }

    #[test]
    fn json_is_escaped() {
        assert_eq!(string("a\"b\\c\n"), "\"a\\\"b\\\\c\\u000a\"");
        let j = run("@main = out & (a a) ~ (#7 out)").to_json();
        assert!(j.starts_with("{\"format\":\"weft-trace\",\"version\":1,"));
        assert!(j.contains("\"rule\":\"annihilate\""));
    }
}
