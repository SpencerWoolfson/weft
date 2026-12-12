//! Native constructors: each `Def` compiled once into a flat expansion plan (runtime-notes §6
//! Compiling #1). Expansion walks a precomputed slot list instead of re-discovering wires and
//! re-testing VAR tags in the raw template every time.
//!
//! Still interaction-net semantics — no LLVM of bodies. The win is less work per `REF` expand.
//! Call [`Book::compile_natives`] on the runtime load path after assemble / prereduce.

use crate::{Agent, CHILD_L, CHILD_R, Book, Def, Kind, Port, Side, TableRef, Tag, comb_children, label};

/// Which wire a template slot belongs to. `u32::MAX` means the slot does not hold a VAR.
#[derive(Clone, Debug)]
pub struct Wires {
    pub of_slot: Vec<u32>,
    /// For each wire id, the two template slot indices that hold its ends (fill order).
    /// Lets single-threaded expand resolve a fully paired wire without scanning `of_slot`.
    pub ends: Vec<[u32; 2]>,
    pub count: u32,
}

impl Wires {
    pub fn number(def: &Def) -> Wires {
        let slots = def.nodes.len() * 2;
        let mut of_slot = vec![u32::MAX; slots];
        let mut ends: Vec<[u32; 2]> = Vec::new();
        let mut count = 0;
        for t in 0..slots {
            let (l, r) = def.nodes[t / 2];
            let p = if t % 2 == 0 { l } else { r };
            if p.tag() == Tag::Var {
                let s = p.slot().0 as usize;
                if s < t {
                    let wid = of_slot[s];
                    of_slot[t] = wid;
                    ends[wid as usize][1] = t as u32;
                } else {
                    of_slot[t] = count;
                    ends.push([t as u32, t as u32]);
                    count += 1;
                }
            }
        }
        Wires { of_slot, ends, count }
    }
}

/// One aux slot of a compiled definition.
#[derive(Clone, Copy, Debug)]
pub enum SlotInit {
    /// ERA, VAL, REF, or a node principal: payload is a template node index when `is_node`.
    Leaf(Port),
    /// End of an internal wire; both ends share the same id.
    Wire(u32),
}

/// A port at a redex side or the root.
#[derive(Clone, Copy, Debug)]
pub enum End {
    Leaf(Port),
    Wire(u32),
}

/// One node of a definition's root pattern: a template node index, and per side whether that aux
/// slot holds another pattern node (`Some(index into NativeDef::pattern)`) or not.
#[derive(Clone, Copy, Debug)]
pub struct PatternNode {
    pub node: usize,
    pub children: [Option<usize>; 2],
}

/// A definition ready for fast expansion. Built once at assemble time.
#[derive(Clone, Debug)]
pub struct NativeDef {
    pub n_nodes: usize,
    pub wires: Wires,
    pub slots: Vec<SlotInit>, // length 2 * n_nodes
    pub redexes: Vec<(End, End)>,
    pub root: End,
    /// The root pattern: the tree of CON nodes reachable from the root through aux slots that hold
    /// a CON principal. `pattern[0]` is the root when the root is a CON, and the vector is empty
    /// otherwise. A fused call binds it against the caller's CONs (runtime-notes §5, "Fused calls").
    pub pattern: Vec<PatternNode>,
    /// The same template sorted by what each slot needs, for calls that do not fuse.
    pub flat: Flat,
    /// One plan per binding shape, for calls that fuse (`plans/straight-line-calls.md`, step 2).
    pub fused: Vec<FusedPlan>,
    /// Shape bitmask (bit `i` set when `pattern[i]` fused) → index into `fused`; `u16::MAX` for a
    /// mask that is not a shape. Length `1 << fuse_limit`, or 0.
    pub shape_of: Vec<u16>,
    /// Only `pattern[..fuse_limit]` can fuse; past it, a pattern node meets the caller as an
    /// ordinary, counted annihilation. Pattern nodes are numbered in discovery order, so every
    /// prefix holds each member's parent.
    pub fuse_limit: usize,
}

/// The most pattern nodes a call fuses, so the shape table stays at most `1 << MAX_PATTERN`
/// entries. The corpus needs at most 13 (2026-11-18).
pub const MAX_PATTERN: usize = 16;

/// The most binding shapes a definition gets plans for. A definition whose pattern has more fuses
/// a shorter prefix of it (`NativeDef::fuse_limit`). The corpus needs at most 45 (2026-11-18).
pub const MAX_SHAPES: usize = 1024;

/// One aux port of a caller node a fused call consumes: `node` indexes `NativeDef::pattern`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Caller {
    pub node: u8,
    pub side: Side,
}

/// One write into the slots of an allocated template node, in a fused call.
#[derive(Clone, Copy, Debug)]
pub enum Step {
    /// The slot holds a leaf: written like the flat plan's lists.
    Leaf(u32, Place),
    /// A wire with both ends in allocated slots, as `(wire, slot, slot)`.
    Pair(u32, u32, u32),
    /// A wire with one end in this slot and the other at a redex side, as `(wire, slot)`.
    Half(u32, u32),
    /// A wire whose other end is a fused slot: the slot takes the caller's argument there.
    Attach(u32, Caller),
}

/// A fused call for one binding shape: the general fused walk with every decision made at load time.
/// The order is the one the general walk used: slot writes in slot order, then the redexes, then
/// the binder's leaves and pairs in pattern order, then freeing the callers in template order.
#[derive(Clone, Debug)]
pub struct FusedPlan {
    /// Template nodes to allocate, in ascending order. The rest fused.
    pub alloc: Vec<u32>,
    pub steps: Vec<Step>,
    /// Wires that need a cell in the multithreaded runtime: those with no end in a fused slot.
    pub cells: Vec<u32>,
    pub redexes: Vec<(Place, Place)>,
    /// A template leaf in a fused slot, linked with the caller's argument there.
    pub leaves: Vec<(Place, Caller)>,
    /// A wire with both ends in fused slots: the two caller arguments are linked.
    pub pairs: Vec<(Caller, Caller)>,
    /// Pattern indices of the caller nodes to free, in template node order.
    pub free: Vec<u8>,
}

/// A definition's template sorted at load time by what each slot needs, so an unfused call walks
/// typed lists instead of deciding per slot (`plans/straight-line-calls.md`, step 1). Slot indices
/// are template slots, `2 * node + side`. Every slot is in exactly one list.
#[derive(Clone, Debug)]
pub struct Flat {
    /// Slots holding a port that names a template node: shift it to the allocated address.
    pub nodes: Vec<(u32, Port)>,
    /// Slots holding `ERA`, `REF` or a `VAL` other than a string: copy it as it is.
    pub constants: Vec<(u32, Port)>,
    /// Slots holding a string literal: the runtime interns it (`realize`).
    pub strings: Vec<(u32, Port)>,
    /// Wires with both ends in node slots, as `(wire, slot, slot)`.
    pub pairs: Vec<(u32, u32, u32)>,
    /// Wires with one end in a node slot and the other at a redex or the root, as `(wire, slot)`.
    pub halves: Vec<(u32, u32)>,
    pub redexes: Vec<(Place, Place)>,
    pub root: Place,
}

/// A redex side or the root, sorted like a slot.
#[derive(Clone, Copy, Debug)]
pub enum Place {
    Node(Port),
    Constant(Port),
    String(Port),
    /// The far end of a wire whose near end is in node slot `slot`.
    Wire { wire: u32, slot: u32 },
    /// The caller's argument at a fused slot (fused calls only).
    Caller(Caller),
}

fn leaf_place(p: Port) -> Place {
    if p.is_node() {
        Place::Node(p)
    } else if is_string(p) {
        Place::String(p)
    } else {
        Place::Constant(p)
    }
}

// How many shapes `pattern[..limit]` has: `product over children of (1 + shapes(child))`.
fn count_shapes(pattern: &[PatternNode], limit: usize, i: usize) -> usize {
    let children = pattern[i].children.into_iter().flatten().filter(|&c| c < limit);
    children.map(|c| 1 + count_shapes(pattern, limit, c)).fold(1, |a, b| a.saturating_mul(b))
}

// Every shape of `pattern[..limit]`, as bitmasks: the sets of pattern nodes that hold the root and
// the parent of each member.
fn shapes(pattern: &[PatternNode], limit: usize, i: usize) -> Vec<u32> {
    let mut out = vec![1u32 << i];
    for c in pattern[i].children.into_iter().flatten().filter(|&c| c < limit) {
        let sub = shapes(pattern, limit, c);
        out = out.iter().flat_map(|&m| std::iter::once(m).chain(sub.iter().map(move |&s| m | s))).collect();
    }
    out
}

impl FusedPlan {
    // Replays the general fused walk (`bind_call` then the fused branch of `expand`, before step 2)
    // for one shape, recording what it would do instead of doing it.
    fn build(def: &NativeDef, mask: u32) -> FusedPlan {
        let pattern = &def.pattern;
        let mut fused_node = vec![None; def.n_nodes];
        for (i, p) in pattern.iter().enumerate().take(def.fuse_limit) {
            if mask & (1 << i) != 0 {
                fused_node[p.node] = Some(i as u8);
            }
        }
        // The binder: walk the shape in the order `bind_call` did (a stack, left side then right).
        let mut wire_end: Vec<Option<Caller>> = vec![None; def.wires.count as usize];
        let mut bound = vec![false; def.wires.count as usize];
        let (mut leaves, mut pairs) = (Vec::new(), Vec::new());
        let mut stack = vec![0usize];
        while let Some(i) = stack.pop() {
            let p = pattern[i];
            for (k, side) in [Side::L, Side::R].into_iter().enumerate() {
                let here = Caller { node: i as u8, side };
                match def.slots[2 * p.node + k] {
                    SlotInit::Wire(w) => {
                        bound[w as usize] = true;
                        match wire_end[w as usize].take() {
                            Some(first) => pairs.push((first, here)),
                            None => wire_end[w as usize] = Some(here),
                        }
                    }
                    SlotInit::Leaf(port) => match p.children[k] {
                        Some(c) if c < def.fuse_limit && mask & (1 << c) != 0 => stack.push(c),
                        _ => leaves.push((leaf_place(port), here)),
                    },
                }
            }
        }
        // The allocated nodes' slots, in slot order.
        let mut steps = Vec::new();
        for (i, &init) in def.slots.iter().enumerate() {
            if fused_node[i / 2].is_some() {
                continue;
            }
            let i = i as u32;
            match init {
                SlotInit::Leaf(p) => steps.push(Step::Leaf(i, leaf_place(p))),
                SlotInit::Wire(w) => {
                    let [a, b] = def.wires.ends[w as usize];
                    if let Some(c) = wire_end[w as usize].take() {
                        steps.push(Step::Attach(i, c));
                    } else if a == b {
                        steps.push(Step::Half(w, i));
                    } else if a == i {
                        steps.push(Step::Pair(w, a, b));
                    }
                }
            }
        }
        let mut place = |e: End| match e {
            End::Leaf(p) => leaf_place(p),
            End::Wire(w) => match wire_end[w as usize].take() {
                Some(c) => Place::Caller(c),
                None => Place::Wire { wire: w, slot: def.wires.ends[w as usize][0] },
            },
        };
        let redexes = def.redexes.iter().map(|&(a, b)| (place(a), place(b))).collect();
        // `fused_node` is indexed by template node, so this is in template order.
        let free = fused_node.iter().flatten().copied().collect();
        FusedPlan {
            alloc: (0..def.n_nodes as u32).filter(|&t| fused_node[t as usize].is_none()).collect(),
            steps,
            cells: (0..def.wires.count).filter(|&w| !bound[w as usize]).collect(),
            redexes,
            leaves,
            pairs,
            free,
        }
    }
}

impl Flat {
    fn build(slots: &[SlotInit], wires: &Wires, redexes: &[(End, End)], root: End) -> Flat {
        let (mut nodes, mut constants, mut strings) = (Vec::new(), Vec::new(), Vec::new());
        let (mut pairs, mut halves) = (Vec::new(), Vec::new());
        for (i, &init) in slots.iter().enumerate() {
            let i = i as u32;
            match init {
                SlotInit::Leaf(p) if p.is_node() => nodes.push((i, p)),
                SlotInit::Leaf(p) if is_string(p) => strings.push((i, p)),
                SlotInit::Leaf(p) => constants.push((i, p)),
                SlotInit::Wire(w) => {
                    // Record each wire once, at its first slot end.
                    let [a, b] = wires.ends[w as usize];
                    if a == i && b == i {
                        halves.push((w, i));
                    } else if a == i {
                        pairs.push((w, a, b));
                    }
                }
            }
        }
        let place = |e: End| match e {
            End::Leaf(p) if p.is_node() => Place::Node(p),
            End::Leaf(p) if is_string(p) => Place::String(p),
            End::Leaf(p) => Place::Constant(p),
            End::Wire(w) => Place::Wire { wire: w, slot: wires.ends[w as usize][0] },
        };
        Flat {
            nodes,
            constants,
            strings,
            pairs,
            halves,
            redexes: redexes.iter().map(|&(a, b)| (place(a), place(b))).collect(),
            root: place(root),
        }
    }
}

fn is_string(p: Port) -> bool {
    p.tag() == Tag::Val && p.value().kind == Kind::String
}

impl NativeDef {
    pub fn compile(def: &Def) -> NativeDef {
        let wires = Wires::number(def);
        let mut slots = Vec::with_capacity(def.nodes.len() * 2);
        for (i, &(l, r)) in def.nodes.iter().enumerate() {
            slots.push(init(&wires, l, 2 * i));
            slots.push(init(&wires, r, 2 * i + 1));
        }
        let redexes: Vec<(End, End)> = def
            .redexes
            .iter()
            .map(|&(a, b)| (end(&wires, a), end(&wires, b)))
            .collect();
        let mut root = end(&wires, def.root);
        let pattern = root_pattern(def);
        // Static child bits, for every CON and SWI, written into every port that names the node.
        let children: Vec<u32> = def.nodes.iter().map(|&(l, r)| child_bits(l, r)).collect();
        let dup_children: Vec<u32> = def.nodes.iter().map(|&(l, r)| dup_child_bits(l, r)).collect();
        let mark = |p: Port| with_children(p, &children, &dup_children);
        for s in &mut slots {
            if let SlotInit::Leaf(p) = s {
                *p = mark(*p);
            }
        }
        let mut redexes: Vec<(End, End)> = redexes;
        for (a, b) in &mut redexes {
            for e in [a, b] {
                if let End::Leaf(p) = e {
                    *p = mark(*p);
                }
            }
        }
        if let End::Leaf(p) = &mut root {
            *p = mark(*p);
        }
        // Built from the marked ports, so the flat lists carry the static child bits too.
        let flat = Flat::build(&slots, &wires, &redexes, root);
        let mut native = NativeDef {
            n_nodes: def.nodes.len(),
            root,
            wires,
            slots,
            redexes,
            pattern,
            flat,
            fused: Vec::new(),
            shape_of: Vec::new(),
            fuse_limit: 0,
        };
        // Only a root that is a CON can bind (`bind_call`); otherwise no call fuses.
        if matches!(native.root, End::Leaf(p) if p.is_con()) {
            let pattern = &native.pattern;
            let mut limit = pattern.len().min(MAX_PATTERN);
            while count_shapes(pattern, limit, 0) > MAX_SHAPES {
                limit -= 1;
            }
            native.fuse_limit = limit;
            let masks = shapes(pattern, limit, 0);
            native.shape_of = vec![u16::MAX; 1 << limit];
            for (k, &m) in masks.iter().enumerate() {
                native.shape_of[m as usize] = k as u16;
            }
            native.fused = masks.iter().map(|&m| FusedPlan::build(&native, m)).collect();
        }
        native
    }
}

// Which of a node's two slots hold a CON principal port, as `CHILD_L | CHILD_R`.
fn child_bits(l: Port, r: Port) -> u32 {
    (if l.is_con() { CHILD_L } else { 0 }) | (if r.is_con() { CHILD_R } else { 0 })
}

// Which of a DUP's two slots hold a DUP principal port, as `CHILD_L | CHILD_R`.
fn dup_child_bits(l: Port, r: Port) -> u32 {
    (if l.is_dup() { CHILD_L } else { 0 }) | (if r.is_dup() { CHILD_R } else { 0 })
}

// The same port with its node's static child bits, when it names a CON, a SWI or a DUP node. A CON or
// a SWI records CON children, and a DUP records DUP children.
fn with_children(p: Port, children: &[u32], dups: &[u32]) -> Port {
    match p.agent() {
        Agent::Dup => {
            let bits = dups[p.payload() as usize] | comb_children(p.ext());
            Port::comb(label(p.ext()), bits, p.payload())
        }
        Agent::Con => {
            let bits = children[p.payload() as usize] | comb_children(p.ext());
            Port::comb(0, bits, p.payload())
        }
        // A constructor node records CON children too: its payload, once a SWI relabels it, lets a
        // fused call descend into the fields (proposals/done/constructor-labels.md).
        Agent::Ctor => {
            let bits = children[p.payload() as usize] | comb_children(p.ext());
            Port::comb(label(p.ext()), bits, p.payload())
        }
        Agent::Swi => {
            let t = TableRef { children: children[p.payload() as usize], ..TableRef::from_ext(p.ext()) };
            Port::new(Tag::Swi, t.ext(), p.payload())
        }
        _ => p,
    }
}

// The root pattern of def, root first, each node before its children.
fn root_pattern(def: &Def) -> Vec<PatternNode> {
    let mut pattern = Vec::new();
    if !def.root.is_con() {
        return pattern;
    }
    // A stack of (template node, index of its PatternNode); children are filled in as found.
    pattern.push(PatternNode { node: def.root.payload() as usize, children: [None, None] });
    let mut stack = vec![0];
    while let Some(i) = stack.pop() {
        let (l, r) = def.nodes[pattern[i].node];
        for (side, p) in [l, r].into_iter().enumerate() {
            if p.is_con() {
                pattern.push(PatternNode { node: p.payload() as usize, children: [None, None] });
                let child = pattern.len() - 1;
                pattern[i].children[side] = Some(child);
                stack.push(child);
            }
        }
    }
    pattern
}

fn init(wires: &Wires, p: Port, slot_index: usize) -> SlotInit {
    if p.tag() == Tag::Var {
        SlotInit::Wire(wires.of_slot[slot_index])
    } else {
        SlotInit::Leaf(p)
    }
}

fn end(wires: &Wires, p: Port) -> End {
    if p.tag() == Tag::Var {
        End::Wire(wires.of_slot[p.slot().0 as usize])
    } else {
        End::Leaf(p)
    }
}

impl Book {
    /// Compile every definition into a [`NativeDef`]. Call after assembling (and after
    /// pre-reduction). Both runtimes expand through `native`.
    pub fn compile_natives(&mut self) {
        self.native = self.defs.iter().map(NativeDef::compile).collect();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::{assemble, parse};

    // Every slot of every definition is in exactly one flat list, every wire is recorded once, and
    // a redex side or root on a wire names that wire's slot end.
    #[test]
    fn flat_plan_covers_every_slot_once() {
        for src in [
            include_str!("../../runtime/programs/fib.ic"),
            include_str!("../../runtime/programs/msort.ic"),
            include_str!("../../runtime/programs/sieve.ic"),
            include_str!("../../runtime/programs/bep.ic"),
            include_str!("../../runtime/programs/alphabeta.ic"),
        ] {
            let mut book = assemble(&parse(src).unwrap()).unwrap().book;
            book.compile_natives();
            for native in &book.native {
                let flat = &native.flat;
                let mut seen = vec![0u32; native.slots.len()];
                let leaves = flat.nodes.iter().chain(&flat.constants).chain(&flat.strings);
                for &(i, _) in leaves {
                    seen[i as usize] += 1;
                }
                for &(_, a, b) in &flat.pairs {
                    seen[a as usize] += 1;
                    seen[b as usize] += 1;
                }
                for &(_, s) in &flat.halves {
                    seen[s as usize] += 1;
                }
                assert!(seen.iter().all(|&n| n == 1), "slots seen {seen:?}");
                assert_eq!(flat.pairs.len() + flat.halves.len(), native.wires.count as usize);
                let ends = flat.redexes.iter().flat_map(|&(a, b)| [a, b]).chain([flat.root]);
                for e in ends {
                    if let Place::Wire { wire, slot } = e {
                        assert!(flat.halves.contains(&(wire, slot)), "a far end on wire {wire}");
                    }
                }
            }
        }
    }

    // Every shape has a plan, and each plan writes every slot of an allocated node exactly once and
    // frees exactly the fused nodes.
    #[test]
    fn fused_plans_cover_every_allocated_slot_once() {
        for src in [
            include_str!("../../runtime/programs/fib.ic"),
            include_str!("../../runtime/programs/msort.ic"),
            include_str!("../../runtime/programs/alphabeta.ic"),
            include_str!("../../runtime/programs/bs.ic"),
        ] {
            let mut book = assemble(&parse(src).unwrap()).unwrap().book;
            book.compile_natives();
            for native in &book.native {
                if native.fused.is_empty() {
                    continue;
                }
                assert_eq!(native.fused.len(), count_shapes(&native.pattern, native.fuse_limit, 0));
                for (mask, &k) in native.shape_of.iter().enumerate() {
                    if k == u16::MAX {
                        continue;
                    }
                    let plan = &native.fused[k as usize];
                    assert_eq!(plan.free.len(), mask.count_ones() as usize);
                    assert_eq!(plan.alloc.len() + plan.free.len(), native.n_nodes);
                    let mut seen = vec![0u32; native.slots.len()];
                    for step in &plan.steps {
                        match *step {
                            Step::Leaf(i, _) | Step::Half(_, i) | Step::Attach(i, _) => seen[i as usize] += 1,
                            Step::Pair(_, a, b) => {
                                seen[a as usize] += 1;
                                seen[b as usize] += 1;
                            }
                        }
                    }
                    for &t in &plan.alloc {
                        let t = t as usize;
                        assert_eq!((seen[2 * t], seen[2 * t + 1]), (1, 1), "node {t} in shape {mask:b}");
                    }
                }
            }
        }
    }
}
