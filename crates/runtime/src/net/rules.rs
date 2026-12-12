//! Interaction rules and the `Machine` trait. Data types live in the `net` crate.

use crate::store::{Handle, Store, Unique};
use net::native::{MAX_PATTERN, NativeDef, SlotInit};
use net::{
    Addr, Agent, Book, CHILD_L, CHILD_R, Kind, Operations, Port, Side, Slot, TableRef, Tag, Value, child_bit,
    comb_children, comb_ext, ctor_tag, is_ctor_label, label, ope_code, ope_ext, ope_ext_imm, ope_imm, ope_imm_value,
    ope_lit, ope_stage,
};

// What the interaction rules need from a runtime. The two runtimes store wires differently, so each
// implements these its own way, and `interact` below is written once for both.
pub trait Machine {
    // Read what is wired to an aux port of a node the current rule owns. Read each slot only just
    // before linking it: in the single-threaded runtime, an earlier link in the same rule may have
    // written a new endpoint into it.
    fn get_aux(&self, node: Port, side: Side) -> Port;
    // Overwrite an aux slot of a node the current rule owns.
    fn set_aux(&mut self, slot: Slot, p: Port);
    // Allocate one node. Its slots hold garbage until the rule fills them.
    fn alloc(&mut self) -> Addr;
    // Free a node the current rule consumed. Nets are linear: once a rule has linked a node's aux
    // ports elsewhere, nothing refers to it any more. Call this only after the rule is done with
    // the node's slots, because the single-threaded runtime forwards wires through them until then.
    fn free(&mut self, node: Port);
    // Wire two aux slots of freshly allocated nodes to each other.
    fn wire(&mut self, x: Slot, y: Slot);
    // Open one end of a wire at `slot`, now, for the other end to `link` against once it's known.
    // Single-threaded: the slot forwards to itself (a dead slot forwards wires during a rule,
    // `CLAUDE.md` "Single-threaded wires"). Multithreaded: a fresh cell, since a wire there is never
    // stored in a slot at all. Generated code needs this for a "half" wire (one end in a freshly
    // allocated slot, the other at a redex side or the root) — straight-line-calls step 5 found
    // writing `Port::var(slot)` by hand is silently wrong on the multithreaded runtime.
    fn open(&mut self, slot: Slot) -> Port;
    // Connect an aux slot of a freshly allocated node to `p`.
    fn attach(&mut self, slot: Slot, p: Port);
    // Connect two ports. Two principal ports meeting make a new redex.
    fn link(&mut self, a: Port, b: Port);
    // Read the operand a stage-1 OPE stored in aux L, consuming that end. Commutation can deliver the
    // operand through a wire, so a VAR is followed to the value waiting at its other end.
    fn take_operand(&mut self, p: Port) -> Port;
    // Follow `p` through wires whose other end has already arrived, to the port left there. A rule
    // uses it to see a value that an earlier rule sent down a wire into a slot this rule now owns.
    fn follow(&mut self, p: Port) -> Port;
    // Which fusions this runtime does, and its tally of interactions they did in place.
    fn fusion(&self) -> Fusion;
    fn fused(&mut self) -> &mut Fused;
    // Expand REF `r` against `other`: copy the definition in, queue its internal redexes, and link
    // its root to `other`. Labels are copied as they are; there are no level offsets.
    fn expand(&mut self, book: &Book, r: Port, other: Port);
    // A template string literal is an index into `book.literals`. The copy that lands in the heap
    // is a store handle, shared with later copies of the same literal (`intern_literal`). Generated
    // code needs this on `Machine` to handle string literals generically (straight-line-calls step
    // 5); `@fib_n` has none, so step 4's hand-written function didn't need it.
    fn realize(&mut self, book: &Book, p: Port) -> Port;
    // A new port will hold this VAL (DUP, or an eager copy in commute). Immediate values do nothing;
    // a handle bumps its refcount.
    fn copy_val(&mut self, p: Port);
    // This VAL port is erased or consumed. Immediate values do nothing; a handle drops its refcount.
    fn erase_val(&mut self, p: Port);
    // Lazy-copy write of a handle. Always returns a [`Unique`]: the same address
    // when the refcount is 1, otherwise a fresh copy.
    fn write_handle<F: FnOnce(&mut Vec<u32>)>(
        &mut self,
        h: Handle,
        f: F,
    ) -> Unique;
    // Allocate a new array object with one reference.
    fn handle_alloc(&mut self, data: Vec<u32>) -> Unique;
    // Run f on the array's words, borrowed (no refcount change, no copy). f must not touch the
    // machine: the store is locked while it runs.
    fn read_handle<R, F: FnOnce(&[u32]) -> R>(&self, h: Handle, f: F) -> R;
    // Allocate a UTF-8 string with one reference.
    fn str_alloc(&mut self, data: String) -> Unique;
    // As `read_handle`, on a string.
    fn read_str<R, F: FnOnce(&str) -> R>(&self, h: Handle, f: F) -> R;
    // Lazy-copy write of a UTF-8 string. Same sharing rule as `write_handle`.
    fn write_str<F: FnOnce(&mut String)>(
        &mut self,
        h: Handle,
        f: F,
    ) -> Unique;
}

// The first expansion of literal `index` allocates it. Each later copy bumps the count, so one
// literal in a definition is one object however many times the definition expands.
//
// The map keeps one reference of its own. Without that, erasing the net's copy frees the slot, and
// the next expansion bumps a free handle. `release_literals` drops the map's references when the
// net is finished, or before another run reuses the store.
pub fn intern_literal(
    store: &Store,
    shared: &mut std::collections::HashMap<u32, Handle>,
    literals: &[String],
    index: u32,
) -> Handle {
    if let Some(&h) = shared.get(&index) {
        store.bump(h);
        return h;
    }
    let text = literals[index as usize].clone();
    let h = store.alloc_utf8(text).handle();
    store.bump(h); // one for the map, one for the copy this returns to the net
    shared.insert(index, h);
    h
}

// Drop the map's own reference to each interned literal. The net's copies, if it still has them,
// stay live.
pub fn release_literals(
    store: &Store,
    shared: &mut std::collections::HashMap<u32, Handle>,
) {
    for (_, h) in shared.drain() {
        store.release(h);
    }
}

pub trait Tracer {
    // Called before each interaction.
    fn interaction(&mut self, a: Port, b: Port);
    // Called after each interaction, with the number of live nodes. The default does nothing, so a
    // tracer that doesn't override it pays nothing: the call is inlined, and the count it was given
    // is computed only to be thrown away, so the compiler drops that too.
    fn live(&mut self, _nodes: usize) {}
    // Called before each interaction with its dependency depth: one more than the max depth of the
    // two ports it consumes. Leaves have depth 0. Only called when `SPAN` is true: tracking depths
    // costs two reads per interaction and a write per allocation, so a tracer that doesn't want
    // span leaves `SPAN` false and the runtime skips the bookkeeping.
    const SPAN: bool = false;
    fn span(&mut self, _depth: u32) {}
}
pub struct NoTrace; // zero-sized, compiles to nothing

impl Tracer for NoTrace {
    fn interaction(&mut self, _: Port, _: Port) {} // empty, so it optimizes away
}

// Which rule of `interact` a redex fires, for counting. Keep `Rule::of` in step with `interact`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Rule {
    Erase,      // ERA meets a node: erasers go to its aux ports
    EraseLeaf,  // ERA meets ERA, a VAL or a REF: nothing happens
    Annihilate, // CON-CON or DUP-DUP with equal ext (a CON's static child bits aside)
    Commute,    // DUP meets CON, OPE, SWI, or a DUP of another level
    Copy,       // DUP meets a VAL or a REF
    Operate,    // VAL meets OPE
    Branch,     // VAL meets SWI
    Expand,     // REF meets anything else
    IllTyped,   // anything else: a panic in debug builds
}

impl Rule {
    pub const ALL: [Rule; 9] = [
        Rule::Erase,
        Rule::EraseLeaf,
        Rule::Annihilate,
        Rule::Commute,
        Rule::Copy,
        Rule::Operate,
        Rule::Branch,
        Rule::Expand,
        Rule::IllTyped,
    ];

    // The rule `interact` applies to a ~ b. The order of the arms matches `interact`.
    pub fn of(a: Port, b: Port) -> Rule {
        use Agent::*;
        match (a.agent(), b.agent()) {
            (Era, _) | (_, Era) if a.is_node() || b.is_node() => Rule::Erase,
            (Era, _) | (_, Era) => Rule::EraseLeaf,
            // Equal labels annihilate; every CON has label 0.
            (Con, Con) | (Dup, Dup) if label(a.ext()) == label(b.ext()) => Rule::Annihilate,
            (Con | Dup | Ope | Swi | Ctor, Dup) | (Dup, Con | Ope | Swi | Ctor) => Rule::Commute,
            (Val | Ref, Dup) | (Dup, Val | Ref) => Rule::Copy,
            (Val, Ope) | (Ope, Val) => Rule::Operate,
            (Val | Ctor, Swi) | (Swi, Val | Ctor) => Rule::Branch,
            // A REF never meets a constructor in lowered code (constructor-labels decision 7).
            (Ref, Ctor) | (Ctor, Ref) => Rule::IllTyped,
            (Ref, _) | (_, Ref) => Rule::Expand,
            _ => Rule::IllTyped,
        }
    }

    // Erasure and annihilation free nodes; everything else can grow the net. Shrink-first scheduling
    // pops these before the rest (§9, "Execution order").
    pub fn shrinks(self) -> bool {
        matches!(self, Rule::Erase | Rule::EraseLeaf | Rule::Annihilate)
    }
}

// Whether a ~ b is a shrinking redex: `Rule::of(a, b).shrinks()`, without classifying the rest. Called
// for every redex the runtimes queue, so it only looks at what decides shrinking.
pub fn shrinks(a: Port, b: Port) -> bool {
    use Tag::*;
    match (a.tag(), b.tag()) {
        (Era, _) | (_, Era) => true,
        // Two labelled combinators with equal labels annihilate, except constructors: two of those
        // meeting is ill-typed.
        (Comb, Comb) => label(a.ext()) == label(b.ext()) && !is_ctor_label(label(a.ext())),
        _ => false,
    }
}

// Two redex stacks: shrinking rules first, then the rest. Both runtimes share this so `link` and
// `reduce` agree on the order. Strong confluence keeps the result the same; peak live nodes drop.
#[derive(Default)]
pub struct RedexQueues {
    pub shrink: Vec<(Port, Port)>,
    pub grow: Vec<(Port, Port)>,
}

impl RedexQueues {
    pub fn push(&mut self, a: Port, b: Port) {
        if shrinks(a, b) {
            self.shrink.push((a, b));
        } else {
            self.grow.push((a, b));
        }
    }

    pub fn pop(&mut self) -> Option<(Port, Port)> {
        self.shrink.pop().or_else(|| self.grow.pop())
    }

    pub fn len(&self) -> usize {
        self.shrink.len() + self.grow.len()
    }

    pub fn is_empty(&self) -> bool {
        self.shrink.is_empty() && self.grow.is_empty()
    }

    /// Active edges in fire-next order (index 0 is what [`Self::pop`] would return).
    pub fn ordered(&self) -> Vec<(Port, Port)> {
        let mut v = Vec::with_capacity(self.len());
        v.extend(self.shrink.iter().rev().copied());
        v.extend(self.grow.iter().rev().copied());
        v
    }

    /// Remove the active edge at `ordered` index `i` (for interactive walk).
    pub fn take_ordered(&mut self, i: usize) -> Option<(Port, Port)> {
        if i < self.shrink.len() {
            let idx = self.shrink.len() - 1 - i;
            return Some(self.shrink.remove(idx));
        }
        let j = i - self.shrink.len();
        if j < self.grow.len() {
            let idx = self.grow.len() - 1 - j;
            Some(self.grow.remove(idx))
        } else {
            None
        }
    }

    // Drain every queued redex into one vec, shrink then grow. Used to seed a steal bag at boot.
    pub fn take_all(&mut self) -> Vec<(Port, Port)> {
        let mut all = std::mem::take(&mut self.shrink);
        all.append(&mut self.grow);
        all
    }

    // Move the older half of the *growing* redexes to `out`. Nothing else leaves this worker:
    // shrinking stays local, and the newest grow stays too (push is at the back; we drain the
    // front). So a worker keeps the redexes it just created, except when this share deliberately
    // exports older grow to feed a stalled worker — that grow fans out into more local work for
    // them (Spencer, 2026-11-12).
    pub fn share_older_half(&mut self, out: &mut Vec<(Port, Port)>) {
        out.append(&mut self.take_older_grow());
    }

    // Older half of grow as a new vec (HVM-style steal publish). Empty if grow has fewer than 2.
    pub fn take_older_grow(&mut self) -> Vec<(Port, Port)> {
        let half = self.grow.len() / 2;
        if half == 0 {
            Vec::new()
        } else {
            self.grow.drain(..half).collect()
        }
    }
}

pub fn con<M: Machine>(m: &mut M, l: Port, r: Port) -> Port {
    let addr = m.alloc();
    m.attach(Slot::new(addr, Side::L), l);
    m.attach(Slot::new(addr, Side::R), r);
    Port::comb(0, 0, addr.0)
}

// Which fusions a runtime does (runtime-notes §5, "Fused calls" and "Fused copies"). Each does in one
// interaction what would otherwise take several, with the same resulting net. All are on by default;
// tests and the runner's `--no-fuse` turn them off to measure what each changes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fusion {
    pub calls: bool,     // a call binds its arguments during expansion
    pub dup_trees: bool, // a value meeting a DUP tree is copied to every leaf at once
    pub copies: bool,    // a DUP meeting a CON copies the CON's static subtree at once
}

impl Fusion {
    pub const ALL: Fusion = Fusion { calls: true, dup_trees: true, copies: true };
    pub const NONE: Fusion = Fusion { calls: false, dup_trees: false, copies: false };
}

impl Default for Fusion {
    fn default() -> Fusion {
        Fusion::ALL
    }
}

// In-place packed work: graph fusions, plus OPER one-shots and later packings (WPI, §6).
// `total()` is fusion-only so `interactions + total()` still matches a `--no-fuse` run.
// `packed()` adds every billed packing for WPI = (interactions + packed) / interactions.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Fused {
    pub calls: u64,
    pub dup_trees: u64,
    pub copies: u64,
    /// One-shot OPER (static literal bit): each replaces a two-step OPER, so +1 work unit.
    pub oper_oneshot: u64,
}

impl Fused {
    pub fn total(self) -> u64 {
        self.calls + self.dup_trees + self.copies
    }

    pub fn packed(self) -> u64 {
        self.total() + self.oper_oneshot
    }

    pub fn add(&mut self, other: Fused) {
        self.calls += other.calls;
        self.dup_trees += other.dup_trees;
        self.copies += other.copies;
        self.oper_oneshot += other.oper_oneshot;
    }
}

// The caller's CON nodes a fused call consumes, indexed like `NativeDef::pattern`
// (runtime-notes §5, "Fused calls"). Where a pattern node meets a caller CON, the pattern node is
// *fused*: never allocated, and the caller's node is freed after the expansion. That is the binder
// annihilation done in place.
pub type Callers = [Port; MAX_PATTERN];

// Match `native`'s root pattern against `other`, the port the REF met, filling `callers`. Returns
// the index of the definition's fused plan for the shape that bound (`NativeDef::fused`), or None
// when `other` isn't a CON the root can bind with. Below the root, a caller node is descended into
// only where its parent's static child bit is set: then it was built in that slot, and every
// runtime and every order sees it there, so both runtimes fuse exactly the same calls and count the
// same interactions. Elsewhere the pattern node is allocated as usual, and its meeting with the
// caller's port later is an ordinary, counted annihilation.
//
// The walk only finds the shape. What to allocate, attach, link and free for it was decided when
// the definition was loaded (`FusedPlan`, `plans/straight-line-calls.md` step 2).
#[inline]
pub fn bind_call<M: Machine>(m: &M, native: &NativeDef, other: Port, callers: &mut Callers) -> Option<usize> {
    // `fused` is empty unless the definition's root is a CON.
    if native.fused.is_empty() || !other.is_con() {
        return None;
    }
    callers[0] = other;
    let mut mask = 1usize;
    // Each pattern node is pushed at most once, so a fixed array is enough.
    let mut stack = [0u8; MAX_PATTERN];
    let mut top = 1;
    while top > 0 {
        top -= 1;
        let i = stack[top] as usize;
        let p = native.pattern[i];
        let o = callers[i];
        for (k, side) in [Side::L, Side::R].into_iter().enumerate() {
            let Some(c) = p.children[k] else { continue };
            if c >= native.fuse_limit || comb_children(o.ext()) & child_bit(side) == 0 {
                continue;
            }
            // The bit says this slot has held a CON since the caller's node was built, so reading
            // it now, before the rest of the call, is safe in both runtimes.
            let q = m.get_aux(o, side);
            debug_assert!(q.is_con(), "a static child bit on a slot without a CON");
            let template_con = matches!(native.slots[2 * p.node + k], SlotInit::Leaf(t) if t.is_con());
            if q.is_con() && template_con {
                callers[c] = q;
                mask |= 1 << c;
                stack[top] = c as u8;
                top += 1;
            }
        }
    }
    let plan = native.shape_of[mask];
    debug_assert!(plan != u16::MAX, "bind_call found a mask that is not a shape");
    Some(plan as usize)
}

/// Give generated code (`plans/straight-line-calls.md` step 7, `host --emit-rs`) first chance at a
/// REF-headed redex before the interpreter. Does the `bind_call`/native lookup once, generically,
/// so a generated crate's own dispatch only needs the match arms: `try_fused`/`try_flat` get the
/// definition id (and, for a fused call, the shape index and bound `callers`) and return whether
/// they had generated code for it. Returns `false` for anything that isn't a REF redex, or whose id
/// has no compiled native (so the caller falls back to [`Machine::expand`], the interpreter).
pub fn try_generated<M: Machine>(
    m: &mut M,
    book: &Book,
    a: Port,
    b: Port,
    try_fused: impl FnOnce(&mut M, &Book, usize, usize, &Callers) -> bool,
    try_flat: impl FnOnce(&mut M, &Book, usize, Port) -> bool,
) -> bool {
    let (r, other) = if a.tag() == Tag::Ref {
        (a, b)
    } else if b.tag() == Tag::Ref {
        (b, a)
    } else {
        return false;
    };
    let id = r.payload() as usize;
    let Some(native) = book.native.get(id) else {
        return false;
    };
    let mut callers: Callers = [Port(0); MAX_PATTERN];
    match m.fusion().calls.then(|| bind_call(m, native, other, &mut callers)).flatten() {
        Some(k) => try_fused(m, book, id, k, &callers),
        None => try_flat(m, book, id, other),
    }
}

// Two nodes of the same agent meet: wire their aux ports pairwise and free both. Each slot is read
// just before it is linked, so a wire between the two nodes' own aux ports forwards correctly.
fn annihilate<M: Machine>(m: &mut M, a: Port, b: Port) {
    for side in [Side::L, Side::R] {
        let x = m.get_aux(a, side);
        let y = m.get_aux(b, side);
        m.link(x, y);
    }
    m.free(a);
    m.free(b);
}

// A DUP meets a leaf (VAL or REF): send the leaf to both outputs. The DUP is consumed.
// A handle gains one reference: one port becomes two.
//
// **Fused DUP trees** (runtime-notes §5, "Fused copies"): where the DUP's static child bits say a
// slot holds a DUP its template built, the leaf is copied into that DUP on the spot instead of as a
// separate `Copy` interaction, all the way down the tree.
pub fn copy_leaf<M: Machine>(m: &mut M, dup: Port, leaf: Port) {
    let tree = m.fusion().dup_trees && comb_children(dup.ext()) != 0;
    m.copy_val(leaf);
    for side in [Side::L, Side::R] {
        let x = m.get_aux(dup, side);
        if tree && comb_children(dup.ext()) & child_bit(side) != 0 {
            debug_assert!(x.is_dup(), "a static DUP child bit on a slot without a DUP");
            m.fused().dup_trees += 1;
            copy_leaf(m, x, leaf);
        } else {
            m.link(x, leaf);
        }
    }
    m.free(dup);
}

// A DUP meets the CON(index, value) a stage-2 `set` parks in aux L: give each output its own CON of
// the two values, and free the DUP and the old CON. As in copy_leaf, this happens inside `commute`,
// so the OPE copies find their CON in aux L when they fire.
fn copy_parked<M: Machine>(m: &mut M, dup: Port, park: Port) {
    let (index, value) = (m.get_aux(park, Side::L), m.get_aux(park, Side::R));
    m.copy_val(index);
    m.copy_val(value);
    for side in [Side::L, Side::R] {
        let y = m.get_aux(dup, side);
        let c = con(m, index, value);
        m.link(y, c);
    }
    m.free(park);
    m.free(dup);
}

// Replace the scalar at index `i`. The byte length can change: `é` is two bytes, `a` is one.
fn replace_scalar(s: &mut String, i: usize, ch: char) {
    let Some((start, old)) = s.char_indices().nth(i) else {
        panic!("set out of bounds");
    };
    let end = start + old.len_utf8();
    let mut buf = [0; 4];
    s.replace_range(start..end, ch.encode_utf8(&mut buf));
}

// Memory ops on handles. All are binary except `set`. Array ops also accept a `String`, and then
// index by Unicode scalar value. `pop` returns `CON(val, handle)`. Folds come later in the memory
// half.
//
// `set` takes three operands, index, value and array, written `i ~ $(.ST v (a r))`. Stage 0 stores
// the index and waits on the value, as a binary op does. Stage 1 parks `CON(index, value)` in aux L
// and sends `CON(OPE stage 2, r)` to meet `(a r)`, which brings the array to the OPE's principal
// port. Stage 2 writes. No store object is made for the arguments (runtime-notes §9, "Programs over
// lots of data").
fn native_operate<M: Machine>(m: &mut M, ope: Port, b: Port, op: Operations, stage: u32) {
    use Tag::*;

    let x = m.get_aux(ope, Side::L);
    let finish = |m: &mut M, ope: Port, result: Port| {
        let r = m.get_aux(ope, Side::R);
        m.link(result, r);
        m.free(ope);
    };

    match (op, stage) {
        (
            Operations::ArrayNew
            | Operations::ArrayLen
            | Operations::ArrayGet
            | Operations::ArrayPush
            | Operations::ArrayPop
            | Operations::ArraySet
            | Operations::StringCat,
            0,
        ) => {
            m.set_aux(Slot::new(ope.addr(), Side::L), b);
            m.link(Port::new(Ope, ope_ext(op.code(), 1), ope.payload()), x);
        }

        (Operations::ArrayNew, 1) => {
            let first = m.take_operand(x);
            let len = first.value();
            let fill = b.value();
            assert!(
                matches!(len.kind, Kind::U32 | Kind::I32) && fill.kind.is_immediate(),
                "ill-typed new: {len:?}, {fill:?}"
            );
            let data = vec![fill.bits; len.bits as usize];
            let h = m.handle_alloc(data);
            m.erase_val(first);
            m.erase_val(b);
            finish(m, ope, Port::val(Value::handle(h.handle())));
        }

        (Operations::ArrayLen, 1) => {
            let first = m.take_operand(x);
            // An array's len is its number of words. A string's len is its number of Unicode
            // scalar values: `"é"` is one, even though its UTF-8 encoding is two bytes.
            let n = match first.value().kind {
                Kind::Handle => {
                    let h = first.value().as_handle().unwrap();
                    m.read_handle(h, |d| d.len()) as u32
                }
                Kind::String => {
                    let h = first.value().as_string().unwrap();
                    m.read_str(h, |s| s.chars().count()) as u32
                }
                _ => panic!("ill-typed len: {first:?}"),
            };
            m.erase_val(first);
            m.erase_val(b);
            finish(m, ope, Port::val(Value::u32(n)));
        }

        (Operations::ArrayGet, 1) => {
            let first = m.take_operand(x);
            let i = b.value();
            assert!(
                matches!(i.kind, Kind::U32 | Kind::I32),
                "ill-typed get index: {i:?}"
            );
            let v = match first.value().kind {
                Kind::Handle => {
                    let h = first.value().as_handle().unwrap();
                    m.read_handle(h, |d| d.get(i.bits as usize).copied())
                        .unwrap_or_else(|| panic!("get out of bounds"))
                }
                Kind::String => {
                    let h = first.value().as_string().unwrap();
                    m.read_str(h, |s| s.chars().nth(i.bits as usize))
                        .map(|c| c as u32)
                        .unwrap_or_else(|| panic!("get out of bounds"))
                }
                _ => panic!("ill-typed get: {first:?}"),
            };
            m.erase_val(first);
            m.erase_val(b);
            finish(m, ope, Port::val(Value::u32(v)));
        }

        // set, stage 1: the index is stored, the value is `b`. Park both, and fetch the array.
        (Operations::ArraySet, 1) => {
            let index = m.take_operand(x);
            let rest = m.get_aux(ope, Side::R); // the `(a r)` tree
            let park = con(m, index, b);
            m.set_aux(Slot::new(ope.addr(), Side::L), park);
            let fetch = m.alloc();
            m.attach(
                Slot::new(fetch, Side::L),
                Port::new(Ope, ope_ext(op.code(), 2), ope.payload()),
            );
            m.wire(Slot::new(fetch, Side::R), Slot::new(ope.addr(), Side::R));
            m.link(Port::comb(0, 0, fetch.0), rest);
        }

        // set, stage 2: the array is `b`. `write_handle` consumes the array's reference, so it is
        // not erased here.
        (Operations::ArraySet, 2) => {
            let park = m.follow(x);
            debug_assert!(park.is_con(), "a stage-2 set has no parked arguments");
            let (index, value) = (m.get_aux(park, Side::L).value(), m.get_aux(park, Side::R).value());
            m.free(park);
            assert!(
                matches!(index.kind, Kind::U32 | Kind::I32) && value.kind.is_immediate(),
                "ill-typed set: index {index:?}, value {value:?}"
            );
            let (idx, val) = (index.bits as usize, value.bits);
            let result = match b.value().kind {
                Kind::Handle => {
                    let arr = b.value().as_handle().unwrap();
                    let out = m.write_handle(arr, |d| {
                        let slot = d
                            .get_mut(idx)
                            .unwrap_or_else(|| panic!("set out of bounds"));
                        *slot = val;
                    });
                    Port::val(Value::handle(out.handle()))
                }
                Kind::String => {
                    let ch = char::from_u32(val)
                        .unwrap_or_else(|| panic!("ill-typed string set: {val:#x}"));
                    let text = b.value().as_string().unwrap();
                    let out = m.write_str(text, |s| replace_scalar(s, idx, ch));
                    Port::val(Value::string(out.handle()))
                }
                _ => panic!("ill-typed set: {b:?}"),
            };
            finish(m, ope, result);
        }

        (Operations::ArrayPush, 1) => {
            let first = m.take_operand(x);
            let v = b.value();
            assert!(
                v.kind.is_immediate(),
                "push of a handle is not supported yet"
            );
            let result = match first.value().kind {
                Kind::Handle => {
                    let h = first.value().as_handle().unwrap();
                    let out = m.write_handle(h, |d| d.push(v.bits));
                    Port::val(Value::handle(out.handle()))
                }
                Kind::String => {
                    let ch = char::from_u32(v.bits)
                        .unwrap_or_else(|| panic!("ill-typed string push: {v:?}"));
                    let h = first.value().as_string().unwrap();
                    let out = m.write_str(h, |s| s.push(ch));
                    Port::val(Value::string(out.handle()))
                }
                _ => panic!("ill-typed push: {first:?}"),
            };
            m.erase_val(b);
            finish(m, ope, result);
        }

        (Operations::ArrayPop, 1) => {
            let first = m.take_operand(x);
            m.erase_val(b);
            let (bits, rest) = match first.value().kind {
                Kind::Handle => {
                    let h = first.value().as_handle().unwrap();
                    let mut popped = None;
                    let out = m.write_handle(h, |d| popped = d.pop());
                    let v = popped.unwrap_or_else(|| panic!("pop on empty array"));
                    (v, Port::val(Value::handle(out.handle())))
                }
                Kind::String => {
                    let h = first.value().as_string().unwrap();
                    let mut popped = None;
                    let out = m.write_str(h, |s| popped = s.pop());
                    let ch = popped.unwrap_or_else(|| panic!("pop on empty string"));
                    (ch as u32, Port::val(Value::string(out.handle())))
                }
                _ => panic!("ill-typed pop: {first:?}"),
            };
            let pair = con(m, Port::val(Value::u32(bits)), rest);
            finish(m, ope, pair);
        }

        (Operations::StringCat, 1) => {
            let first = m.take_operand(x);
            let a = first
                .value()
                .as_string()
                .unwrap_or_else(|| panic!("ill-typed cat: {first:?}"));
            let other = b
                .value()
                .as_string()
                .unwrap_or_else(|| panic!("ill-typed cat: {b:?}"));
            // A copy: `write_str` below locks the store, so `other` can't stay borrowed.
            let extra = m.read_str(other, str::to_owned);
            m.erase_val(b);
            let out = m.write_str(a, |s| s.push_str(&extra));
            finish(m, ope, Port::val(Value::string(out.handle())));
        }

        _ => panic!("bad native stage: {op:?} stage {stage}"),
    }
}

/// `Eq` on two strings compares UTF-8 contents (not handle indices). Other ops use `evaluate`.
fn eq_or_evaluate<M: Machine>(m: &mut M, op: Operations, signed: bool, a: Value, b: Value) -> Value {
    if op == Operations::Eq && a.kind == Kind::String && b.kind == Kind::String {
        let ha = a.as_string().expect("String kind");
        let hb = b.as_string().expect("String kind");
        let eq = if ha == hb {
            true
        } else {
            // Copy one side so we do not nest `read_str` under the store lock.
            let left = m.read_str(ha, str::to_owned);
            m.read_str(hb, |right| left == right)
        };
        return Value::bool(eq);
    }
    op.evaluate(signed, a, b)
}

// Apply the interaction rule for the redex a ~ b.
pub fn interact<M: Machine>(m: &mut M, book: &Book, a: Port, b: Port) {
    // Match on the agent: a `Comb` is a `Con` (label 0) or a `Dup` (label 1 and up). The names match
    // the `Tag` names, so ports are built with `Tag::` spelled out.
    use Agent::*;
    match (a.agent(), b.agent()) {
        // ERA meets a binary node: push an eraser onto each aux port
        // (read each slot just before linking it, as in the annihilation rule)
        (Era, _) if b.is_node() => {
            for side in [Side::L, Side::R] {
                let x = m.get_aux(b, side);
                m.link(Port::new(Tag::Era, 0, 0), x);
            }
            m.free(b);
        }
        // ERA meets a leaf (ERA, VAL or REF). Immediate values and REFs need nothing; a handle drops.
        // This arm must come before the flip: ERA-ERA would otherwise flip to ERA-ERA forever.
        (Era, _) => {
            if b.tag() == Tag::Val {
                m.erase_val(b);
            }
        }
        (_, Era) => interact(m, book, b, a), // flip so the rules above handle it

        // Same agent, same ext: annihilate by wiring aux ports pairwise
        // Read each slot only just before linking it. If a wire runs between two aux ports of the
        // dying nodes (as in λx.x), linking the left pair writes the new endpoint into a right slot,
        // and the right pair has to see it. A dead slot acts as a forwarding cell for its wire.
        // Equal labels annihilate (every CON has label 0). Static child bits (`CHILD_L`, `CHILD_R`)
        // don't take part in matching.
        (Con, Con) | (Dup, Dup) if label(a.ext()) == label(b.ext()) => annihilate(m, a, b),
        // A DUP copying a CON with static CON children copies the whole static subtree at once.
        (Con, Dup) if m.fusion().copies && comb_children(a.ext()) != 0 => copy_data(m, b, a),
        (Dup, Con) if m.fusion().copies && comb_children(b.ext()) != 0 => copy_data(m, a, b),

        // DUP-DUP with different levels, and DUP copying a CON, a constructor, an OPE or a SWI.
        (Con, Dup)
        | (Dup, Con)
        | (Ctor, Dup)
        | (Dup, Ctor)
        | (Dup, Dup)
        | (Ope, Dup)
        | (Dup, Ope)
        | (Swi, Dup)
        | (Dup, Swi) => commute(m, a, b),

        // A DUP copies a leaf by sending it to both outputs. A REF is copied as a pointer, not
        // expanded.
        (Val | Ref, Dup) => copy_leaf(m, b, a),
        (Dup, Val | Ref) => copy_leaf(m, a, b),

        // OPE ext = op code << 3 | lit << 2 | stage (2 bits). aux L is the other operand / scratch,
        // aux R the result. Stage 0..1 for binary compute; ArraySet also uses stage 2. The lit bit
        // is set only when a template built aux L as a VAL (Spencer, 2026-11-13): one-shot OPER.
        (Val, Ope) => interact(m, book, b, a), // flip so OPE comes first
        (Ope, Val) => {
            let code = ope_code(a.ext());
            let op = Operations::from_code(code);
            let stage = ope_stage(a.ext());
            if op.is_native() {
                native_operate(m, a, b, op, stage);
            } else if stage == 0 {
                let signed = Operations::is_signed(code);
                let x = m.get_aux(a, Side::L);
                let r = m.get_aux(a, Side::R);
                // Short-circuit: the principal-port value alone decides. Erase the other operand
                // and emit the result. Only works when that deciding value arrives on the active
                // side first (Spencer, 2026-11-12).
                if let Some(result) = op.short_circuit(signed, b.value()) {
                    m.erase_val(b);
                    m.link(Port::new(Tag::Era, 0, 0), x);
                    m.link(Port::val(result), r);
                    m.free(a);
                } else if ope_lit(a.ext()) {
                    // One interaction: template put a VAL in aux L. Do not key off a dynamic Val in
                    // the slot (wire arrival order would disagree between runtimes).
                    debug_assert_eq!(x.tag(), Tag::Val, "static literal bit without a VAL in aux L");
                    let result = eq_or_evaluate(m, op, signed, b.value(), x.value());
                    m.erase_val(b);
                    m.erase_val(x);
                    m.link(Port::val(result), r);
                    m.free(a);
                    m.fused().oper_oneshot += 1;
                } else {
                    // Store the first operand, flip the stage, and wait on x. Node-layout 2b,
                    // "imm-in-ext": if b is small enough, pack it into the stage-1 node's own ext
                    // instead of writing it to aux L — `commute`'s eager-copy path reads it back
                    // with `ope_imm`/`ope_imm_value`. Keep `code` so the signed bit survives the
                    // stage change; clear lit either way.
                    let next = match ope_ext_imm(code, 1, b.value()) {
                        Some(ext) => Port::new(Tag::Ope, ext, a.payload()),
                        None => {
                            m.set_aux(Slot::new(a.addr(), Side::L), b);
                            Port::new(Tag::Ope, ope_ext(code, 1), a.payload())
                        }
                    };
                    m.link(next, x);
                }
            } else {
                // Stage 1: both operands known. Handles among them must drop. Node-layout 2b: an
                // imm-packed operand lives in `a`'s own ext, not in a slot, so there is nothing to
                // read from the heap or resolve across a wire for it.
                let first = if ope_imm(a.ext()) {
                    Port::val(ope_imm_value(a.ext()))
                } else {
                    m.take_operand(m.get_aux(a, Side::L))
                };
                let r = m.get_aux(a, Side::R);
                let result = eq_or_evaluate(
                    m,
                    op,
                    Operations::is_signed(code),
                    first.value(),
                    b.value(),
                );
                m.erase_val(first);
                m.erase_val(b);
                m.link(Port::val(result), r);
                m.free(a);
            }
        }
        // A SWI is a dependent REF: the value picks which definition of its table to expand.
        (Val, Swi) => interact(m, book, b, a), // flip so SWI comes first
        (Swi, Val) => dispatch(m, book, a, b),
        (Ctor, Swi) => interact(m, book, b, a), // flip so SWI comes first
        (Swi, Ctor) => dispatch_ctor(m, book, a, b),
        // REF meets anything else (ERA and DUP are handled above): expand the definition.
        // A REF never meets a constructor in lowered code (constructor-labels decision 7).
        (Ref, Ctor) | (Ctor, Ref) => debug_assert!(false, "ill-typed: a REF met a constructor"),
        (Ref, _) => m.expand(book, a, b),
        (_, Ref) => m.expand(book, b, a),

        _ => debug_assert!(false, "ill-typed pair"),
    }
}

// A SWI, a dependent REF, meets the value `v`: pick a branch from its table and turn the SWI node into
// CON(args, r), which the branch's root (args r) will meet. On k < s - 1, where s is the table's size,
// that CON meets branch k. On a larger k it meets the last branch, the default, as CON(k, CON(args, r)),
// so the default receives k unchanged. An exact table (`?=[…]`) has no default: every branch is
// chosen by k alone and gets CON(args, r), and a k past the end is ill-typed.
//
// **Fused rule** (runtime-notes §9, "Tables: open points"): expand the branch here instead of
// queueing `REF ~ CON` and counting a separate Expand. Same result; one fewer interaction and one
// fewer trip through the redex stacks. Nothing is freed: the SWI node lives on as the CON.
// A SWI on an exact table meets a constructor node (proposals/done/constructor-labels.md §3.3): branch k is
// the constructor's tag. The constructor node becomes the payload pair by being named with label 0:
// its fields stay in its slots, and only the port that names it changes. A branch's root binds the
// fields in its own pattern, so a fused call takes them from the payload in place. One interaction,
// counted as `Branch`.
//
// - On a table whose SWIs pass args (`?=[…](args r)`), the SWI node becomes CON(args, r) as in
//   `dispatch`, and one new CON(payload, CON(args, r)) meets the branch, whose root is
//   ((fields) (args r)). Both slots of the new CON hold node ports from the start, so it carries both
//   static child bits.
// - On a table with `empty_env` (`?=[…](* r)`), the branch root is ((fields) r), and the SWI node
//   itself becomes CON(payload, r): no new node. Its args slot held `*`. When `env_era` says that `*`
//   is the template's, it is simply overwritten; on a copy the slot is a wire whose `*` may still be
//   on its way, so an eraser is linked to it, as a branch with an args slot would have done.
fn dispatch_ctor<M: Machine>(m: &mut M, book: &Book, swi: Port, ctor: Port) {
    let t = TableRef::from_ext(swi.ext());
    let table = &book.tables[t.table as usize];
    debug_assert!(table.exact, "ill-typed: a constructor met a table with a default");
    let k = ctor_tag(label(ctor.ext())) as usize;
    assert!(
        k < table.branches.len(),
        "ill-typed: constructor {k} past an exact table of {}",
        table.branches.len()
    );
    let payload = Port::comb(0, comb_children(ctor.ext()), ctor.payload());
    if table.empty_env {
        if !t.env_era {
            let args = m.get_aux(swi, Side::L);
            m.link(Port::new(Tag::Era, 0, 0), args);
        }
        m.set_aux(Slot::new(swi.addr(), Side::L), payload);
        let node = Port::comb(0, CHILD_L | (t.children & CHILD_R), swi.payload());
        m.expand(book, Port::new(Tag::Ref, 0, table.branches[k]), node);
        return;
    }
    let node = Port::comb(0, t.children, swi.payload());
    let arg = con(m, payload, node);
    let arg = Port::comb(0, CHILD_L | CHILD_R, arg.payload());
    m.expand(book, Port::new(Tag::Ref, 0, table.branches[k]), arg);
}

fn dispatch<M: Machine>(m: &mut M, book: &Book, swi: Port, v: Port) {
    let t = TableRef::from_ext(swi.ext());
    let table = &book.tables[t.table as usize];
    let branches = &table.branches;
    let value = v.value();
    // false and true count as 0 and 1, so an if/else is the table [else then].
    let k = match value.kind {
        Kind::Bool | Kind::U32 => value.bits as usize,
        // I32 is a cycle mod 2^32, so it has no order to index a table by.
        Kind::I32 | Kind::Handle | Kind::String => panic!("ill-typed: SWI on {value:?}"),
    };
    // The same node and aux ports, retagged, with the SWI's static child bits.
    let node = Port::comb(0, t.children, swi.payload());
    let last = branches.len() - 1;
    if table.exact {
        assert!(k <= last, "ill-typed: value {k} past an exact table of {}", branches.len());
        m.erase_val(v);
        m.expand(book, Port::new(Tag::Ref, 0, branches[k]), node);
        return;
    }
    let (branch, arg) = if k < last {
        // The value chose a branch and is not passed on, so a handle would drop here.
        m.erase_val(v);
        (branches[k], node)
    } else {
        // The new CON holds `node` in its aux R from the start: a static child.
        let default = con(m, v, node);
        (branches[last], Port::comb(0, CHILD_R, default.payload()))
    };
    m.expand(book, Port::new(Tag::Ref, 0, branch), arg);
}

// **Fused copies** (runtime-notes §5, "Fused copies"): a DUP meets a CON whose static child bits say
// some slots hold CONs its builder put there. Copying it node by node would be one `Commute` per CON
// of that static subtree plus a `Copy` per VAL leaf (A1); this copies the subtree at once, with the
// same result: two copies of every node, values attached on the spot (billed in `fused.copies`), and
// a DUP copy at every other child. Each slot is read just before it is linked, as in `commute`, so
// wires between nodes of the subtree forward correctly. The copies keep the static bits, since their
// children are built in place.
fn copy_data<M: Machine>(m: &mut M, dup: Port, con: Port) {
    let level = label(dup.ext());
    let (c1, c2) = copy_con(m, level, con);
    let a = m.get_aux(dup, Side::L);
    m.link(a, c1);
    let b = m.get_aux(dup, Side::R);
    m.link(b, c2);
    m.free(dup);
}

// Two copies of `con` and of its static CON subtree. Every CON below the top is a commutation done
// in place.
fn copy_con<M: Machine>(m: &mut M, level: u32, con: Port) -> (Port, Port) {
    let (n1, n2) = (m.alloc(), m.alloc());
    for side in [Side::L, Side::R] {
        let (s1, s2) = (Slot::new(n1, side), Slot::new(n2, side));
        let x = m.get_aux(con, side);
        if comb_children(con.ext()) & child_bit(side) != 0 {
            debug_assert!(x.is_con(), "a static CON child bit on a slot without a CON");
            m.fused().copies += 1;
            let (k1, k2) = copy_con(m, level, x);
            m.attach(s1, k1);
            m.attach(s2, k2);
        } else {
            // Everything else, a VAL included, goes through a new DUP and pays its own interaction.
            // Copying a VAL found here in place made the counts differ: a VAL that arrived through
            // a wire sits in this slot on the single-threaded runtime but in a wire cell on the
            // multithreaded one (A1, runtime-notes §6; found by nqueens.sexpr).
            let d = m.alloc();
            m.wire(Slot::new(d, Side::L), s1);
            m.wire(Slot::new(d, Side::R), s2);
            m.link(x, Port::comb(level, 0, d.0));
        }
    }
    m.free(con);
    (Port::new(Tag::Comb, con.ext(), n1.0), Port::new(Tag::Comb, con.ext(), n2.0))
}

// Commute a ~ b: put a copy of b on each of a's aux ports and a copy of a on each of b's,
// with the copies' aux ports cross-wired. Copies keep their tag and ext (level, op code, stage).
fn commute<M: Machine>(m: &mut M, a: Port, b: Port) {
    let (b1, b2, a1, a2) = (m.alloc(), m.alloc(), m.alloc(), m.alloc());
    m.wire(Slot::new(b1, Side::L), Slot::new(a1, Side::L));
    m.wire(Slot::new(b1, Side::R), Slot::new(a2, Side::L));
    m.wire(Slot::new(b2, Side::L), Slot::new(a1, Side::R));
    m.wire(Slot::new(b2, Side::R), Slot::new(a2, Side::R));

    // A copy's slots hold wires to new DUPs, so its static child bits (and OPE lit, and a SWI's
    // `env_era`) are cleared.
    let at = |p: Port, addr: Addr| {
        let ext = match p.tag() {
            Tag::Comb => comb_ext(label(p.ext()), 0),
            Tag::Ope => ope_ext(ope_code(p.ext()), ope_stage(p.ext())),
            Tag::Swi => TableRef { children: 0, env_era: false, ..TableRef::from_ext(p.ext()) }.ext(),
            _ => p.ext(),
        };
        Port::new(p.tag(), ext, addr.0)
    };
    let targets = [
        (a, Side::L, at(b, b1)),
        (a, Side::R, at(b, b2)),
        (b, Side::L, at(a, a1)),
        (b, Side::R, at(a, a2)),
    ];
    // Read each old slot just before linking it, as in annihilation: a self-wired node
    // (like λx.x) forwards through its dead slots.
    for (old, side, copy) in targets {
        // A stage-1 OPE made by an earlier commutation can hold its operand at the far end of a
        // wire rather than in aux L, in the multithreaded runtime, so follow the wire to it. Only
        // there: following other wires would make whether a value is copied on the spot depend on
        // timing, and with it the interaction count. An imm-packed operand (node-layout 2b) lives
        // in `old`'s own ext, not in a slot at all, so there's nothing to read or follow for it.
        let stored_operand = old.tag() == Tag::Ope && ope_stage(old.ext()) >= 1 && side == Side::L;
        let x = if stored_operand && ope_imm(old.ext()) {
            Port::val(ope_imm_value(old.ext()))
        } else if stored_operand {
            m.follow(m.get_aux(old, side))
        } else {
            m.get_aux(old, side)
        };
        // Eager copy only for a stage-1+ OPE's stored aux-L operand (Spencer, 2026-11-13, A1):
        // ordinary VALs link and pay a later Copy, so both runtimes count the same meetings.
        if stored_operand && x.tag() == Tag::Val && copy.is_dup() {
            // Copy now instead of queueing a VAL-DUP redex. An OPE in stage 1 keeps its first operand
            // in aux L and reads it as a VAL, so the copies must land before the OPE copies can fire.
            // The DUP copy is used up on the spot, so copy_leaf frees it.
            copy_leaf(m, copy, x);
        } else if stored_operand && ope_stage(old.ext()) == 2 && copy.is_dup() {
            // A stage-2 set parks CON(index, value) in aux L and reads it as a CON: copy it now, too.
            copy_parked(m, copy, x);
        } else {
            m.link(x, copy);
        }
    }
    m.free(a);
    m.free(b);
}

#[cfg(test)]
mod tests {
    use super::*;

    // `shrinks` must agree with `Rule::of(..).shrinks()`, which it shortcuts in the redex queues.
    #[test]
    fn shrinks_agrees_with_rule_of() {
        use crate::net::{CHILD_L, CHILD_R};
        let ports = [
            Port::new(Tag::Era, 0, 0),
            Port::val(Value::u32(3)),
            Port::new(Tag::Ref, 0, 1),
            Port::comb(0, 0, 2),
            Port::comb(0, CHILD_L | CHILD_R, 3),
            Port::comb(0, CHILD_L, 4),
            Port::new(Tag::Comb, 1, 5),
            Port::new(Tag::Comb, 2, 6),
            Port::new(Tag::Ope, ope_ext(0, 0), 7),
            Port::new(Tag::Swi, 0, 8),
            Port::comb(crate::net::CTOR_BIT | 1, 0, 9),
            Port::comb(crate::net::CTOR_BIT | 1, 0, 10),
            Port::comb(crate::net::CTOR_BIT, 0, 11),
        ];
        for a in ports {
            for b in ports {
                assert_eq!(shrinks(a, b), Rule::of(a, b).shrinks(), "{a:?} ~ {b:?}");
            }
        }
    }

    // Node-layout 2b, "imm-in-ext": `j` is a wire, not a template literal, so this OPE is not
    // `lit` — but the value that actually arrives at it first (4) is small, so it should be
    // packed into the stage-1 node's own ext instead of written to aux L. Hand-traced: `j ~ #3u`
    // resolves structurally at boot (one wire end is a Var, so `link` just writes VAL(3) into the
    // slot — no interaction yet); `#4u` meeting the OPE's principal is interaction 1 (stores 4 as
    // imm, links the new stage-1 node to the VAL(3) already sitting where `x` pointed); that link
    // is two non-Var ports meeting, so it is interaction 2, which reads 4 back via `ope_imm_value`
    // and computes 4 + 3.
    #[test]
    fn non_lit_ope_packs_a_small_first_operand_into_ext() {
        use crate::singlethread::{Heap, boot, reduce};
        use crate::syntax::load_str;

        let src = "@main = out\n  #4u ~ $(.AD j out)\n  j ~ #3u";
        let program = load_str(src).unwrap();
        let main = program.id("main").unwrap();
        let (mut net, out) = boot(&program.book, main);
        let mut count = 0u64;
        struct Count<'a>(&'a mut u64);
        impl crate::net::Tracer for Count<'_> {
            fn interaction(&mut self, _: Port, _: Port) {
                *self.0 += 1;
            }
        }
        reduce(&mut net, &program.book, &mut Count(&mut count));
        assert_eq!(count, 2);
        assert_eq!(net.heap.get(out).value(), Value::u32(7));
    }

    #[test]
    fn a_later_copy_bumps_after_the_net_drops_its_copy() {
        let store = Store::default();
        let mut shared = std::collections::HashMap::new();
        let literals = vec!["hi".to_string()];
        let h = intern_literal(&store, &mut shared, &literals, 0);
        assert_eq!(store.refs(h), 2);
        store.release(h); // the net erased its copy; the map still holds the object
        let again = intern_literal(&store, &mut shared, &literals, 0);
        assert_eq!(again, h);
        assert_eq!(store.refs(h), 2);
        release_literals(&store, &mut shared);
        store.release(again);
        assert_eq!(store.live(), 0);
    }

    #[test]
    fn share_older_half_only_drains_grow() {
        // push classifies by Rule::of: CON~CON (same ext) shrinks; VAL~VAL is IllTyped (grows).
        let p = |n: u32| Port::val(Value::u32(n));
        let con = |addr: u32| Port::comb(0, 0, addr);
        let mut q = RedexQueues::default();
        q.push(con(0), con(1)); // Annihilate → shrink
        q.push(con(2), con(3)); // Annihilate → shrink
        q.push(p(10), p(11)); // grow
        q.push(p(12), p(13)); // grow
        q.push(p(14), p(15)); // grow
        q.push(p(16), p(17)); // grow
        assert_eq!(q.shrink.len(), 2);
        assert_eq!(q.grow.len(), 4);
        let mut out = Vec::new();
        q.share_older_half(&mut out);
        assert_eq!(out.len(), 2, "half of four grow");
        assert_eq!(q.shrink.len(), 2, "shrink stays local");
        assert_eq!(q.grow.len(), 2, "newest half of grow stays");
        assert_eq!(out[0], (p(10), p(11)));
        assert_eq!(out[1], (p(12), p(13)));
        assert_eq!(q.grow[0], (p(14), p(15)));
        assert_eq!(q.grow[1], (p(16), p(17)));
        // Two grow left: half is 1, so one older leaves and one stays.
        let mut out2 = Vec::new();
        q.share_older_half(&mut out2);
        assert_eq!(out2, vec![(p(14), p(15))]);
        assert_eq!(q.grow, vec![(p(16), p(17))]);
        // One grow left: half is 0, so share is a no-op.
        let mut out3 = Vec::new();
        q.share_older_half(&mut out3);
        assert!(out3.is_empty());
        assert_eq!(q.grow.len(), 1);
        assert_eq!(q.shrink.len(), 2, "shrink still untouched");
    }
}
