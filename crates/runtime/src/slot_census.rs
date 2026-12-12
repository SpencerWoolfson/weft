//! Slot census for the node-redesign research (`proposals/node-redesign.md` §6.1, Q1 and Q3).
//!
//! Answers "what do a node's two slots actually hold?" and "how wide are the structures that
//! binary nodes encode?". It drives the single-threaded runtime one redex at a time from the
//! outside (`peek_redex`, then `step`) and only reads the heap, so the rules and the hot loop are
//! unchanged and the run gives the same answer and interaction count as a plain `reduce`.
//!
//! Three views:
//! - **Consumed:** for each redex, the aux slots of each node on either side, just before it fires.
//! - **Born:** each template's slots, weighted by how many times that definition expands. An upper
//!   bound: fused calls skip allocating the nodes of a definition's root pattern.
//! - **Shapes:** the right spine of `CON`s under a consumed `CON` (a wide `CON` candidate), the
//!   same-level `DUP` tree under a consumed `DUP` (a fat `DUP` candidate), and the chain of `OPE`s
//!   under a consumed `OPE` (an expression-agent candidate, `proposals/node-redesign.md` §6.1 Q13).

use std::collections::BTreeMap;
use std::fmt;

use crate::net::{Agent, Book, Kind, NoTrace, Operations, Port, Rule, label, ope_code, ope_imm, ope_lit, ope_stage};
use crate::singlethread::{Heap, Net, peek_redex, step};

// Counters are indexed by `Agent as usize`: Var 0, Ref 1, Era 2, Val 3, Con 4, Dup 5, Ope 6, Swi 7
// (a `Comb` with label 0 is `Con`, with a higher label `Dup`).
// A slot's class is the tag of the port it holds: `Var` is a wire end, `Ref`/`Era`/`Val` are
// constants, and a node tag is the principal port of a child node.
type SlotTable = [[[u64; Agent::COUNT]; 2]; Agent::COUNT]; // [agent][side][class]

const TAGS: [Agent; Agent::COUNT] = [
    Agent::Var,
    Agent::Ref,
    Agent::Era,
    Agent::Val,
    Agent::Con,
    Agent::Dup,
    Agent::Ope,
    Agent::Swi,
    Agent::Ctor,
];
const AGENTS: [Agent; 5] = [Agent::Con, Agent::Dup, Agent::Ope, Agent::Swi, Agent::Ctor];
const SHAPE_CAP: u32 = 64; // walks stop here; the histograms show the cap as "≥64"

#[derive(Default)]
pub struct SlotCensus {
    pub interactions: u64,
    consumed: SlotTable,
    born: SlotTable,
    // `OPE` slots by stage, since a stage-1 `OPE` keeps its first operand in aux L.
    ope_by_stage: [[[u64; Agent::COUNT]; 2]; 3], // [stage][side][class]
    // Kinds of `VAL`s found in consumed slots.
    val_kinds: [u64; 8],
    expansions: BTreeMap<u32, u64>, // def id → times expanded
    nodes_born: u64,                // template nodes × expansions (upper bound on allocation)
    con_spine: BTreeMap<u32, u64>,  // right-spine length under a consumed CON → count
    dup_tree: BTreeMap<u32, u64>,   // nodes in the same-level DUP tree under a consumed DUP
    // Q13: chain length under a consumed OPE (how many OPEs in a row feed each other's principal
    // port via aux R) → count, and the same, but only when every OPE in the chain already holds a
    // VAL in its stored operand (aux L) — the case an expression agent could fire in one step.
    ope_chain: BTreeMap<u32, u64>,
    ope_chain_ready: BTreeMap<u32, u64>,
    // Node-layout prototype 2b feasibility (`proposals/node-layout.md`, "imm-in-ext"): a stage-0,
    // non-lit, non-native, non-short-circuited OPE meeting a VAL is a candidate to pack that value
    // into spare `ext` bits instead of writing it to aux L. Read-only; `net::interact` is untouched.
    imm_candidates: u64,
    imm_fits: [u64; 4],     // Bool/U32 values fitting unsigned in <= 8/12/14/16 bits, of imm_candidates
    imm_fits_i32: [u64; 4], // same, but I32 counted too (by magnitude, signed), of imm_candidates
}

impl SlotCensus {
    /// Reduce `net` to normal form, recording every redex. `book` must be the one `net` runs.
    pub fn run<H: Heap>(&mut self, net: &mut Net<H>, book: &Book, main: u32) {
        *self.expansions.entry(main).or_default() += 1; // `boot` expands @main once
        while let Some((a, b)) = peek_redex(net) {
            self.observe(net, a, b);
            step(net, book, &mut NoTrace);
        }
        self.weigh_templates(book);
    }

    fn observe<H: Heap>(&mut self, net: &Net<H>, a: Port, b: Port) {
        self.interactions += 1;
        if Rule::of(a, b) == Rule::Expand {
            let r = if a.agent() == Agent::Ref { a } else { b };
            *self.expansions.entry(r.payload()).or_default() += 1;
        }
        self.observe_imm_candidate(a, b);
        for p in [a, b] {
            if !p.is_node() {
                continue;
            }
            let (l, r) = net.aux(p);
            for (side, s) in [(0, l), (1, r)] {
                let class = s.agent() as usize;
                self.consumed[p.agent() as usize][side][class] += 1;
                if s.agent() == Agent::Val {
                    self.val_kinds[s.value().kind as usize] += 1;
                }
                if p.agent() == Agent::Ope {
                    self.ope_by_stage[ope_stage(p.ext()) as usize % 3][side][class] += 1;
                }
            }
            match p.agent() {
                Agent::Con => {
                    *self.con_spine.entry(con_spine(net, p)).or_default() += 1;
                }
                Agent::Dup => {
                    *self.dup_tree.entry(dup_tree(net, p)).or_default() += 1;
                }
                Agent::Ope => {
                    let (len, ready) = ope_chain(net, p);
                    *self.ope_chain.entry(len).or_default() += 1;
                    if ready {
                        *self.ope_chain_ready.entry(len).or_default() += 1;
                    }
                }
                _ => {}
            }
        }
    }

    // Node-layout 2b: would this (Ope, Val) meeting reach the "store the arriving value in aux L"
    // branch of the real rule (`net::rules`, `(Ope, Val)`, stage 0, non-lit, non-native, not
    // short-circuited)? If so, record whether that value would fit a packed-into-`ext` immediate.
    fn observe_imm_candidate(&mut self, a: Port, b: Port) {
        let (ope, val) = match (a.agent(), b.agent()) {
            (Agent::Ope, Agent::Val) => (a, b),
            (Agent::Val, Agent::Ope) => (b, a),
            _ => return,
        };
        if ope_stage(ope.ext()) != 0 || ope_lit(ope.ext()) {
            return; // only the non-lit stage-0 case ever writes a value into aux L
        }
        let code = ope_code(ope.ext());
        let op = Operations::from_code(code);
        if op.is_native() {
            return; // a different code path (`native_operate`), out of scope for 2b
        }
        let v = val.value();
        if op.short_circuit(Operations::is_signed(code), v).is_some() {
            return; // decided from the principal value alone; aux L is erased, not stored
        }
        self.imm_candidates += 1;
        if matches!(v.kind, Kind::Bool | Kind::U32) {
            for (i, bits) in [8u32, 12, 14, 16].into_iter().enumerate() {
                if v.bits < 1u32 << bits {
                    self.imm_fits[i] += 1;
                }
            }
        }
        // I32's bits are two's-complement; a "small" signed value has a small magnitude either way.
        let magnitude = if v.kind == Kind::I32 { (v.bits as i32).unsigned_abs() } else { v.bits };
        if matches!(v.kind, Kind::Bool | Kind::U32 | Kind::I32) {
            for (i, bits) in [8u32, 12, 14, 16].into_iter().enumerate() {
                if magnitude < 1u32 << (bits - 1) {
                    self.imm_fits_i32[i] += 1;
                }
            }
        }
    }

    // Template slots, each counted once per expansion of its definition.
    fn weigh_templates(&mut self, book: &Book) {
        for (&id, &times) in &self.expansions {
            let def = &book.defs[id as usize];
            self.nodes_born += times * def.nodes.len() as u64;
            // A template node's agent is the tag on whichever port points at it.
            let mut agent = vec![None; def.nodes.len()];
            let mut note = |p: Port| {
                if p.is_node() && (p.payload() as usize) < agent.len() {
                    agent[p.payload() as usize] = Some(p.agent());
                }
            };
            note(def.root);
            for &(x, y) in def.redexes.iter().chain(def.nodes.iter()) {
                note(x);
                note(y);
            }
            for (i, &(l, r)) in def.nodes.iter().enumerate() {
                let Some(t) = agent[i] else { continue };
                self.born[t as usize][0][l.agent() as usize] += times;
                self.born[t as usize][1][r.agent() as usize] += times;
            }
        }
    }
}

// How many CONs in a row hang off aux R, starting with `p` itself.
fn con_spine<H: Heap>(net: &Net<H>, p: Port) -> u32 {
    let mut n = 1;
    let mut cur = p;
    while n < SHAPE_CAP {
        let (_, r) = net.aux(cur);
        if r.agent() != Agent::Con {
            break;
        }
        n += 1;
        cur = r;
    }
    n
}

// How many OPEs in a row feed each other's principal port via aux R, starting with `p` itself
// (Q13: chain length), and whether every one of them already holds its stored operand right now.
// At stage 0 a lit OPE's aux L is a template VAL from the start; at stage 1+ it is the operand
// stored when the earlier interaction fired (`runtime::net::rules`, `(Ope, Val)`, stage 1 comment:
// "both operands known") — either in aux L as a VAL, or, since node-layout 2b ("imm-in-ext"),
// packed into the node's own `ext` with nothing written to aux L at all (`ope_imm`). Either way,
// this one node needs nothing further to fire once its principal port's value arrives.
fn ope_chain<H: Heap>(net: &Net<H>, p: Port) -> (u32, bool) {
    let mut n = 0;
    let mut ready = true;
    let mut cur = p;
    loop {
        n += 1;
        let (l, r) = net.aux(cur);
        if l.agent() != Agent::Val && !ope_imm(cur.ext()) {
            ready = false;
        }
        if n >= SHAPE_CAP || r.agent() != Agent::Ope {
            break;
        }
        cur = r;
    }
    (n, ready)
}

// How many DUPs of `p`'s level form a tree under `p` (through either aux slot), counting `p`.
fn dup_tree<H: Heap>(net: &Net<H>, p: Port) -> u32 {
    let level = label(p.ext());
    let mut n = 0;
    let mut stack = vec![p];
    while let Some(d) = stack.pop() {
        n += 1;
        if n >= SHAPE_CAP {
            break;
        }
        let (l, r) = net.aux(d);
        for s in [l, r] {
            if s.agent() == Agent::Dup && label(s.ext()) == level {
                stack.push(s);
            }
        }
    }
    n
}

impl SlotCensus {
    pub fn absorb(&mut self, o: &SlotCensus) {
        self.interactions += o.interactions;
        // `as_flattened` views a nested array as one flat slice, so each table adds in one pass.
        add(self.consumed.as_flattened_mut().as_flattened_mut(), o.consumed.as_flattened().as_flattened());
        add(self.born.as_flattened_mut().as_flattened_mut(), o.born.as_flattened().as_flattened());
        add(self.ope_by_stage.as_flattened_mut().as_flattened_mut(), o.ope_by_stage.as_flattened().as_flattened());
        add(&mut self.val_kinds, &o.val_kinds);
        self.nodes_born += o.nodes_born;
        // Def ids differ between books, so only the total number of expansions is kept.
        let total: u64 = o.expansions.values().sum();
        *self.expansions.entry(u32::MAX).or_default() += total;
        for (k, v) in &o.con_spine {
            *self.con_spine.entry(*k).or_default() += v;
        }
        for (k, v) in &o.dup_tree {
            *self.dup_tree.entry(*k).or_default() += v;
        }
        for (k, v) in &o.ope_chain {
            *self.ope_chain.entry(*k).or_default() += v;
        }
        for (k, v) in &o.ope_chain_ready {
            *self.ope_chain_ready.entry(*k).or_default() += v;
        }
        self.imm_candidates += o.imm_candidates;
        add(&mut self.imm_fits, &o.imm_fits);
        add(&mut self.imm_fits_i32, &o.imm_fits_i32);
    }

    /// Template nodes × expansions: an upper bound on nodes allocated (fused calls skip some).
    pub fn nodes_born(&self) -> u64 {
        self.nodes_born
    }

    /// Interactions the census ran.
    pub fn interactions(&self) -> u64 {
        self.interactions
    }

    /// Consumed slots of `agent` on `side` (0 = aux L) holding a port of tag `class`.
    pub fn consumed(&self, agent: Agent, side: usize, class: Agent) -> u64 {
        self.consumed[agent as usize][side][class as usize]
    }
}

// Adds src into dst element by element.
fn add(dst: &mut [u64], src: &[u64]) {
    for (d, s) in dst.iter_mut().zip(src) {
        *d += s;
    }
}

// One table block: rows are agent × side, columns are slot classes, then the constant share.
fn write_table(f: &mut fmt::Formatter, title: &str, t: &SlotTable) -> fmt::Result {
    writeln!(f, "{title}")?;
    write!(f, "{:<10}", "slot")?;
    for c in TAGS {
        write!(f, "{:>12}", format!("{c:?}"))?;
    }
    writeln!(f, "{:>10}{:>10}", "const%", "wire%")?;
    let mut all = [0u64; Agent::COUNT];
    for agent in AGENTS {
        for (side, name) in [(0, "L"), (1, "R")] {
            let row = &t[agent as usize][side];
            let total: u64 = row.iter().sum();
            if total == 0 {
                continue;
            }
            write!(f, "{:<10}", format!("{agent:?}.{name}"))?;
            for (sum, &n) in all.iter_mut().zip(row) {
                write!(f, "{n:>12}")?;
                *sum += n;
            }
            let konst = row[Agent::Val as usize] + row[Agent::Ref as usize] + row[Agent::Era as usize];
            writeln!(
                f,
                "{:>9.1}%{:>9.1}%",
                100.0 * konst as f64 / total as f64,
                100.0 * row[Agent::Var as usize] as f64 / total as f64
            )?;
        }
    }
    let total: u64 = all.iter().sum();
    if total > 0 {
        write!(f, "{:<10}", "all")?;
        for c in all {
            write!(f, "{c:>12}")?;
        }
        let konst = all[Agent::Val as usize] + all[Agent::Ref as usize] + all[Agent::Era as usize];
        writeln!(
            f,
            "{:>9.1}%{:>9.1}%",
            100.0 * konst as f64 / total as f64,
            100.0 * all[Agent::Var as usize] as f64 / total as f64
        )?;
    }
    Ok(())
}

// Chain length against how often every member of that chain was already ready (Q13).
fn write_ope_chain(f: &mut fmt::Formatter, total: &BTreeMap<u32, u64>, ready: &BTreeMap<u32, u64>) -> fmt::Result {
    let grand: u64 = total.values().sum();
    if grand == 0 {
        return Ok(());
    }
    let grand_ready: u64 = ready.values().sum();
    writeln!(f, "OPE chain under a consumed OPE, and how often every link already holds a VAL (Q13, total {grand})")?;
    let weighted: u64 = total.iter().map(|(k, v)| *k as u64 * v).sum();
    for (k, v) in total {
        let r = ready.get(k).copied().unwrap_or(0);
        let k_str = if *k >= SHAPE_CAP { format!("≥{SHAPE_CAP}") } else { k.to_string() };
        writeln!(
            f,
            "  len {k_str:>4}  {v:>12}  {:>5.1}%   all-ready {r:>12}  {:>5.1}% of this length",
            100.0 * *v as f64 / grand as f64,
            100.0 * r as f64 / *v as f64
        )?;
    }
    writeln!(f, "  mean length {:.2}", weighted as f64 / grand as f64)?;
    writeln!(f, "  all-ready overall {grand_ready} ({:.1}% of all chains)", 100.0 * grand_ready as f64 / grand as f64)
}

fn write_hist(f: &mut fmt::Formatter, title: &str, h: &BTreeMap<u32, u64>) -> fmt::Result {
    let total: u64 = h.values().sum();
    if total == 0 {
        return Ok(());
    }
    writeln!(f, "{title} (total {total})")?;
    let weighted: u64 = h.iter().map(|(k, v)| *k as u64 * v).sum();
    for (k, v) in h {
        let k = if *k >= SHAPE_CAP { format!("≥{SHAPE_CAP}") } else { k.to_string() };
        writeln!(f, "  {k:>4}  {v:>12}  {:>5.1}%", 100.0 * *v as f64 / total as f64)?;
    }
    writeln!(f, "  mean {:.2}", weighted as f64 / total as f64)
}

impl fmt::Display for SlotCensus {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let expansions: u64 = self.expansions.values().sum();
        writeln!(f, "interactions {:>12}", self.interactions)?;
        writeln!(f, "expansions   {expansions:>12}")?;
        writeln!(f, "nodes born   {:>12}  (template nodes × expansions; upper bound)", self.nodes_born)?;
        writeln!(f)?;
        write_table(f, "Consumed slots (nodes in a redex, just before it fires)", &self.consumed)?;
        writeln!(f)?;
        write_table(f, "Born slots (template slots × expansions)", &self.born)?;
        writeln!(f)?;
        writeln!(f, "Consumed OPE slots by stage")?;
        for (st, stage) in self.ope_by_stage.iter().enumerate() {
            for (side, name) in [(0, "L"), (1, "R")] {
                let row = &stage[side];
                if row.iter().sum::<u64>() == 0 {
                    continue;
                }
                write!(f, "  stage {st} {name}:")?;
                for (c, n) in row.iter().enumerate() {
                    if *n > 0 {
                        write!(f, " {:?} {n}", TAGS[c])?;
                    }
                }
                writeln!(f)?;
            }
        }
        write!(f, "Consumed VAL kinds:")?;
        for (k, n) in self.val_kinds.iter().enumerate() {
            if *n > 0 {
                write!(f, " {:?} {n}", crate::net::Kind::from_code(k as u32))?;
            }
        }
        writeln!(f)?;
        writeln!(f)?;
        write_hist(f, "CON right spine under a consumed CON", &self.con_spine)?;
        write_hist(f, "Same-level DUP tree under a consumed DUP (nodes)", &self.dup_tree)?;
        write_ope_chain(f, &self.ope_chain, &self.ope_chain_ready)?;
        if self.imm_candidates > 0 {
            writeln!(f, "node-layout 2b candidates (stage-0, non-lit OPE meets VAL, total {})", self.imm_candidates)?;
            for (bits, n) in [8u32, 12, 14, 16].into_iter().zip(self.imm_fits) {
                writeln!(f, "  fits Bool/U32     <{bits:>2} bits  {n:>12}  {:>5.1}%", 100.0 * n as f64 / self.imm_candidates as f64)?;
            }
            for (bits, n) in [8u32, 12, 14, 16].into_iter().zip(self.imm_fits_i32) {
                writeln!(
                    f,
                    "  fits Bool/U32/I32 <{bits:>2} bits  {n:>12}  {:>5.1}%",
                    100.0 * n as f64 / self.imm_candidates as f64
                )?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::singlethread::{boot, reduce};
    use crate::syntax::load_str;

    #[test]
    fn census_reads_slots_and_changes_nothing() {
        // (a a) ~ (#7 out): one annihilation. The left CON holds a wire in both slots; the right
        // one holds a VAL in aux L and a wire in aux R.
        let src = "@main = out & (a a) ~ (#7 out)";
        let program = load_str(src).unwrap();
        let main = program.id("main").unwrap();

        let (mut plain, out_plain) = boot(&program.book, main);
        reduce(&mut plain, &program.book, &mut NoTrace);

        let (mut net, out) = boot(&program.book, main);
        let mut c = SlotCensus::default();
        c.run(&mut net, &program.book, main);

        assert_eq!(c.interactions, 1);
        assert_eq!(net.heap.get(out), plain.heap.get(out_plain));
        let con = |side, class| c.consumed(Agent::Con, side, class);
        assert_eq!(con(0, Agent::Var) + con(0, Agent::Val), 2);
        assert_eq!(con(0, Agent::Val), 1);
        assert_eq!(con(1, Agent::Var), 2);
        assert_eq!(c.con_spine.get(&1), Some(&2));
    }

    #[test]
    fn ope_chain_counts_length_and_readiness() {
        // (4 + 3) * 2. Both OPEs are one-shot literals (`#3u` and `#2u` sit in aux L from the
        // template), so each fires the moment its principal port's value arrives, with nothing to
        // wait on — the "every link already holds a VAL" case Q13 asks about.
        let src = "@main = out\n  #4u ~ $(.AD #3u t)\n  t ~ $(.ML #2u out)";
        let program = load_str(src).unwrap();
        let main = program.id("main").unwrap();

        let (mut net, out) = boot(&program.book, main);
        let mut c = SlotCensus::default();
        c.run(&mut net, &program.book, main);

        assert_eq!(c.interactions, 2); // one-shot Add, then one-shot MulLo
        assert_eq!(net.heap.get(out).value().bits, 14); // (4 + 3) * 2

        // Observed once as the 2-long head (Add feeding Mul) and once as the 1-long tail (Mul
        // alone, its own result wire leads out of the net, not to another OPE).
        assert_eq!(c.ope_chain.get(&2), Some(&1));
        assert_eq!(c.ope_chain.get(&1), Some(&1));
        // Both chains were fully ready: every OPE in each already held its stored operand.
        assert_eq!(c.ope_chain_ready.get(&2), Some(&1));
        assert_eq!(c.ope_chain_ready.get(&1), Some(&1));
    }
}
