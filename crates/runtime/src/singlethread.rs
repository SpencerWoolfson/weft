//! The single-threaded runtime: the reference implementation.
//!
//! A wire between two aux slots is stored as a VAR in each, pointing at the other slot. Linking
//! writes straight into the slot at the other end. That is fast, but only safe with one thread:
//! when a wire runs through a node that is being consumed, the dead slot forwards the new endpoint
//! to whichever link reads it next (see `net::Machine::get_aux`).

use std::cell::Cell;
use std::collections::HashMap;

use crate::net::{
    Addr, Book, Callers, Fused, Fusion, Kind, Machine, Port, RedexQueues, Side, Slot, Tag, Tracer, Value, bind_call,
    interact, intern_literal, release_literals, shift,
};
// `shift` is used by the native expand path.
use crate::store::{Handle, Store, Unique};
use crate::native::{FusedPlan, MAX_PATTERN, NativeDef, Place, Step};

pub trait Heap {
    fn alloc(&mut self) -> Addr;
    fn free(&mut self, addr: Addr);
    fn get(&self, slot: Slot) -> Port;
    fn set(&self, slot: Slot, p: Port);
    fn swap(&self, slot: Slot, p: Port) -> Port;
    // How many nodes are allocated and not yet freed.
    fn live(&self) -> usize;
}

// Single-threaded heap: two slots per node, and a free list of nodes to reuse.
// Cell lets `set` take &self, as the Heap trait requires. Cell<Port> has the same layout as a plain u64.
#[derive(Default)]
pub struct VecHeap {
    slots: Vec<Cell<Port>>,
    free: Vec<Addr>,
}

impl Heap for VecHeap {
    fn alloc(&mut self) -> Addr {
        self.free.pop().unwrap_or_else(|| {
            let addr = Addr((self.slots.len() / 2) as u32);
            self.slots.push(Cell::new(Port::new(Tag::Era, 0, 0)));
            self.slots.push(Cell::new(Port::new(Tag::Era, 0, 0)));
            addr
        })
    }
    fn free(&mut self, addr: Addr) {
        self.free.push(addr)
    }
    fn get(&self, slot: Slot) -> Port {
        self.slots[slot.0 as usize].get()
    }
    fn set(&self, slot: Slot, p: Port) {
        self.slots[slot.0 as usize].set(p)
    }
    fn swap(&self, slot: Slot, p: Port) -> Port {
        self.slots[slot.0 as usize].replace(p)
    }
    fn live(&self) -> usize {
        self.slots.len() / 2 - self.free.len()
    }
}

#[derive(Default)]
pub struct Net<H: Heap> {
    pub heap: H,
    pub redexes: RedexQueues,
    pub store: Store, // reference-counted objects behind handle VALs
    addrs: Vec<Addr>, // scratch space for `expand`, kept to avoid allocating every time
    // Which fusions to do (all by default), and how many interactions they did in place.
    pub fusion: Fusion,
    pub fused: Fused,
    // Literal index → store handle. The map owns one reference, so later expansions still find the
    // object after the net has dropped its copies. `release_literals` drops that reference when the
    // net reaches normal form.
    shared: HashMap<u32, Handle>,
    // Depth of each node address, for span. Allocations during a redex inherit `redex_depth`.
    node_depth: Vec<u32>,
    redex_depth: u32,
    track_span: bool, // whether the tracer wants span (`Tracer::SPAN`), set before each interaction
    // Straight-line-calls step 4: when set, `expand` calls `generated::fib_n_fused` (hand-written)
    // or `generated::flat::gen_fib_fib_n` (step 5's generated flat function) for this one def id,
    // instead of the general walk, if the call fuses both of `@fib_n`'s pattern nodes (fused case)
    // or doesn't fuse at all (flat case). Test-only; no production dispatch reads this yet.
    pub test_generated_fib_n: Option<u32>,
    // Step 6: when set, the fused branch calls `generated::fused::gen_fib_fib_n_shape1` (the
    // *generated*, not hand-written, fused function) instead. Separate from `test_generated_fib_n`
    // so step 4's test keeps exercising the hand-written one.
    pub test_generated_fused: Option<u32>,
}

impl<H: Heap> Net<H> {
    // Allocate a handle with one reference and return its VAL port.
    pub fn alloc_handle(&mut self, data: Vec<u32>) -> Port {
        Port::val(Value::handle(self.store.alloc(data).handle()))
    }
}

impl<H: Heap> Net<H> {
    // Expand a call that does not fuse by walking the definition's flat plan (`native::Flat`):
    // every per-slot decision was made at load time, so each list is one kind of write.
    // All slot writes go to freshly allocated nodes, so their order doesn't matter; the redexes
    // and the root are linked in template order, as the general path does.
    fn expand_flat(&mut self, book: &Book, native: &NativeDef, other: Port) {
        let flat = &native.flat;
        let mut addrs = std::mem::take(&mut self.addrs);
        addrs.clear();
        for _ in 0..native.n_nodes {
            addrs.push(self.alloc());
        }
        // Template slot index → heap slot. A closure over the local `addrs`, not over `self`,
        // so it can be used while `self` is borrowed mutably.
        let slot = |i: u32| Slot::new(addrs[i as usize / 2], if i.is_multiple_of(2) { Side::L } else { Side::R });
        for &(i, p) in &flat.nodes {
            self.heap.set(slot(i), shift(p, &addrs));
        }
        for &(i, p) in &flat.constants {
            self.heap.set(slot(i), p);
        }
        for &(i, p) in &flat.strings {
            let p = self.realize(book, p);
            self.heap.set(slot(i), p);
        }
        for &(_, a, b) in &flat.pairs {
            let (a, b) = (slot(a), slot(b));
            self.heap.set(a, Port::var(b));
            self.heap.set(b, Port::var(a));
        }
        // A wire whose other end is a redex side or the root: the slot holds a VAR to itself until
        // that side is linked, and linking `Port::var(slot)` writes the port into it.
        for &(_, s) in &flat.halves {
            let s = slot(s);
            self.heap.set(s, Port::var(s));
        }
        let place = |this: &mut Self, p: Place| match p {
            Place::Node(p) => shift(p, &addrs),
            Place::Constant(p) => p,
            Place::String(p) => this.realize(book, p),
            Place::Wire { slot: s, .. } => Port::var(slot(s)),
            Place::Caller(_) => unreachable!("a flat plan has no callers"),
        };
        for &(a, b) in &flat.redexes {
            let a = place(self, a);
            let b = place(self, b);
            self.link(a, b);
        }
        let root = place(self, flat.root);
        self.link(root, other);
        self.addrs = addrs;
    }

    // Expand a fused call by walking its shape's plan (`native::FusedPlan`). The steps are the
    // general fused walk's, in its order. In particular a caller's argument is read only just before
    // it is attached or linked (the forwarding rule), because an earlier link may have written a
    // new endpoint into the caller's dead slot.
    fn expand_fused(&mut self, book: &Book, native: &NativeDef, plan: &FusedPlan, callers: &Callers) {
        let mut addrs = std::mem::take(&mut self.addrs);
        addrs.clear();
        // A fused node is never allocated; its placeholder address is never read.
        addrs.resize(native.n_nodes, Addr(u32::MAX));
        for &t in &plan.alloc {
            addrs[t as usize] = self.alloc();
        }
        let slot = |i: u32| Slot::new(addrs[i as usize / 2], if i.is_multiple_of(2) { Side::L } else { Side::R });
        let place = |this: &mut Self, p: Place| match p {
            Place::Node(p) => shift(p, &addrs),
            Place::Constant(p) => p,
            Place::String(p) => this.realize(book, p),
            Place::Wire { slot: s, .. } => Port::var(slot(s)),
            Place::Caller(c) => this.get_aux(callers[c.node as usize], c.side),
        };
        for &step in &plan.steps {
            match step {
                Step::Leaf(i, p) => {
                    let p = place(self, p);
                    self.heap.set(slot(i), p);
                }
                Step::Pair(_, a, b) => {
                    let (a, b) = (slot(a), slot(b));
                    self.heap.set(a, Port::var(b));
                    self.heap.set(b, Port::var(a));
                }
                Step::Half(_, s) => {
                    let s = slot(s);
                    self.heap.set(s, Port::var(s));
                }
                Step::Attach(i, c) => {
                    let arg = self.get_aux(callers[c.node as usize], c.side);
                    self.attach(slot(i), arg);
                }
            }
        }
        for &(a, b) in &plan.redexes {
            let a = place(self, a);
            let b = place(self, b);
            self.link(a, b);
        }
        // What the binder annihilations would have linked, in the same way.
        for &(p, c) in &plan.leaves {
            let p = place(self, p);
            let arg = self.get_aux(callers[c.node as usize], c.side);
            self.link(p, arg);
        }
        for &(c1, c2) in &plan.pairs {
            let a = self.get_aux(callers[c1.node as usize], c1.side);
            let b = self.get_aux(callers[c2.node as usize], c2.side);
            self.link(a, b);
        }
        for &i in &plan.free {
            self.fused.calls += 1;
            self.free(callers[i as usize]);
        }
        self.addrs = addrs;
    }

    // Read what is wired to a node's two aux ports.
    // Both are read at once, so rules don't use this: linking the first could write into the second.
    pub fn aux(&self, node: Port) -> (Port, Port) {
        let addr = node.addr();
        (
            self.heap.get(Slot::new(addr, Side::L)),
            self.heap.get(Slot::new(addr, Side::R)),
        )
    }
}

impl<H: Heap> Machine for Net<H> {
    fn get_aux(&self, node: Port, side: Side) -> Port {
        self.heap.get(Slot::new(node.addr(), side))
    }

    fn set_aux(&mut self, slot: Slot, p: Port) {
        self.heap.set(slot, p);
    }

    fn alloc(&mut self) -> Addr {
        let addr = self.heap.alloc();
        if self.track_span {
            let i = addr.0 as usize;
            if i >= self.node_depth.len() {
                self.node_depth.resize(i + 1, 0);
            }
            self.node_depth[i] = self.redex_depth;
        }
        addr
    }

    fn free(&mut self, node: Port) {
        self.heap.free(node.addr());
    }

    fn fusion(&self) -> Fusion {
        self.fusion
    }

    fn fused(&mut self) -> &mut Fused {
        &mut self.fused
    }

    fn wire(&mut self, x: Slot, y: Slot) {
        self.heap.set(x, Port::var(y));
        self.heap.set(y, Port::var(x));
    }

    fn open(&mut self, slot: Slot) -> Port {
        let p = Port::var(slot);
        self.heap.set(slot, p);
        p
    }

    fn attach(&mut self, slot: Slot, p: Port) {
        self.link(Port::var(slot), p);
    }

    fn link(&mut self, a: Port, b: Port) {
        match (a.tag(), b.tag()) {
            (Tag::Var, _) => {
                self.heap.set(a.slot(), b);
                if b.tag() == Tag::Var {
                    self.heap.set(b.slot(), a);
                }
            }
            (_, Tag::Var) => self.heap.set(b.slot(), a),
            _ => self.redexes.push(a, b), // two principals meet: shrink stack or grow stack
        }
    }

    // Links write straight into slots, so a stored operand is already in place.
    fn take_operand(&mut self, p: Port) -> Port {
        p
    }

    // Links write straight into slots, so a port that has arrived is already there.
    fn follow(&mut self, p: Port) -> Port {
        p
    }

    fn expand(&mut self, book: &Book, r: Port, other: Port) {
        let id = r.payload() as usize;
        // Prefer the compiled constructor; fall back to the raw template when natives are empty
        // (hand-built books in unit tests).
        if let Some(native) = book.native.get(id) {
            // A fused call binds the root pattern against `other` in place (`bind_call`), which
            // picks the plan for the shape that bound.
            let mut callers: Callers = [Port(0); MAX_PATTERN];
            match self.fusion.calls.then(|| bind_call(self, native, other, &mut callers)).flatten() {
                Some(k) => {
                    // Step 4 proof: the hand-written function only knows @fib_n's one shape (every
                    // pattern node fused), so fall through to the general plan for any other call.
                    let full = (1u32 << native.pattern.len()) - 1;
                    let fully_fused = native.shape_of.get(full as usize) == Some(&(k as u16));
                    if self.test_generated_fused == Some(id as u32) && fully_fused {
                        crate::generated::fused::gen_fib_fib_n_shape1(self, book, &callers);
                    } else if self.test_generated_fib_n == Some(id as u32) && fully_fused {
                        crate::generated::fib_n_fused(self, &callers);
                    } else {
                        self.expand_fused(book, native, &native.fused[k], &callers);
                    }
                }
                None => {
                    // Step 5 proof: the generated flat function for @fib_n only.
                    if self.test_generated_fib_n == Some(id as u32) {
                        crate::generated::flat::gen_fib_fib_n(self, book, other);
                    } else {
                        self.expand_flat(book, native, other);
                    }
                }
            }
            return;
        }
        let def = &book.defs[id];
        let mut addrs = std::mem::take(&mut self.addrs);
        addrs.clear();
        addrs.extend(def.nodes.iter().map(|_| self.heap.alloc()));
        for (&addr, &(l, rr)) in addrs.iter().zip(&def.nodes) {
            let left = self.realize(book, relocate(l, &addrs));
            let right = self.realize(book, relocate(rr, &addrs));
            self.heap.set(Slot::new(addr, Side::L), left);
            self.heap.set(Slot::new(addr, Side::R), right);
        }
        for &(x, y) in &def.redexes {
            let x = self.realize(book, relocate(x, &addrs));
            let y = self.realize(book, relocate(y, &addrs));
            self.link(x, y);
        }
        let root = self.realize(book, relocate(def.root, &addrs));
        self.link(root, other);
        self.addrs = addrs;
    }

    // A template string is a literal index. The copy that lands in the heap is a store handle.
    // No-literal books (fib, bep, …) skip the kind check on every leaf.
    #[inline]
    fn realize(&mut self, book: &Book, p: Port) -> Port {
        if book.literals.is_empty() {
            return p;
        }
        if p.tag() == Tag::Val && p.value().kind == Kind::String {
            let h = intern_literal(&self.store, &mut self.shared, &book.literals, p.payload());
            Port::val(Value::string(h))
        } else {
            p
        }
    }

    fn copy_val(&mut self, p: Port) {
        if p.tag() == Tag::Val
            && let Some(h) = p.value().as_stored()
        {
            self.store.bump(h);
        }
    }

    fn erase_val(&mut self, p: Port) {
        if p.tag() == Tag::Val
            && let Some(h) = p.value().as_stored()
        {
            self.store.release(h);
        }
    }

    fn write_handle<F: FnOnce(&mut Vec<u32>)>(&mut self, h: Handle, f: F) -> Unique {
        self.store.write(h, f)
    }

    fn handle_alloc(&mut self, data: Vec<u32>) -> Unique {
        self.store.alloc(data)
    }

    fn read_handle<R, F: FnOnce(&[u32]) -> R>(&self, h: Handle, f: F) -> R {
        self.store.read(h, f)
    }

    fn str_alloc(&mut self, data: String) -> Unique {
        self.store.alloc_utf8(data)
    }

    fn read_str<R, F: FnOnce(&str) -> R>(&self, h: Handle, f: F) -> R {
        self.store.read_utf8(h, f)
    }

    fn write_str<F: FnOnce(&mut String)>(&mut self, h: Handle, f: F) -> Unique {
        self.store.write_utf8(h, f)
    }
}

pub fn reduce<H: Heap, T: Tracer>(net: &mut Net<H>, book: &Book, t: &mut T) {
    t.live(net.heap.live());
    while step(net, book, t) {}
}

fn port_depth<H: Heap>(net: &Net<H>, p: Port) -> u32 {
    if p.is_node() {
        net.node_depth
            .get(p.addr().0 as usize)
            .copied()
            .unwrap_or(0)
    } else {
        0
    }
}

fn fire<H: Heap, T: Tracer>(net: &mut Net<H>, book: &Book, t: &mut T, a: Port, b: Port) {
    fire_one(net, book, t, a, b);
    if net.redexes.is_empty() {
        release_literals(&net.store, &mut net.shared);
    }
}

// One interaction, without the check for normal form that `fire` adds.
fn fire_one<H: Heap, T: Tracer>(net: &mut Net<H>, book: &Book, t: &mut T, a: Port, b: Port) {
    net.track_span = T::SPAN;
    if T::SPAN {
        let depth = 1 + port_depth(net, a).max(port_depth(net, b));
        net.redex_depth = depth;
        t.span(depth);
    }
    t.interaction(a, b);
    interact(net, book, a, b);
    t.live(net.heap.live());
}

/// Fire every redex queued now, as one parallel round: they share no nodes, so an ideal machine
/// with a core per redex would fire them all at once. Redexes they create wait for the next round.
/// Returns how many fired (0 at normal form). Used by `--trace` (`crate::trace`).
pub fn step_round<H: Heap, T: Tracer>(net: &mut Net<H>, book: &Book, t: &mut T) -> usize {
    let round = net.redexes.take_all();
    for &(a, b) in &round {
        // Not `fire`: the queue is empty while this round runs, and `fire` would take that for
        // normal form and release the literals a later redex of this round may still expand.
        fire_one(net, book, t, a, b);
    }
    if net.redexes.is_empty() {
        release_literals(&net.store, &mut net.shared);
    }
    round.len()
}

/// Fire one redex (shrink-first). Returns `false` when the queue is empty.
pub fn step<H: Heap, T: Tracer>(net: &mut Net<H>, book: &Book, t: &mut T) -> bool {
    let Some((a, b)) = net.redexes.pop() else {
        return false;
    };
    fire(net, book, t, a, b);
    true
}

/// Fire the active edge at `ordered` index `i`. Returns `false` if out of range.
pub fn step_at<H: Heap, T: Tracer>(net: &mut Net<H>, book: &Book, t: &mut T, i: usize) -> bool {
    let Some((a, b)) = net.redexes.take_ordered(i) else {
        return false;
    };
    fire(net, book, t, a, b);
    true
}

// As `fire`, but a REF-headed redex goes to `try_ref` first; `interact` (so `Machine::expand`, the
// interpreter) only runs when `try_ref` returns `false`. `plans/straight-line-calls.md` step 7:
// the generated crate's `try_ref` wraps `net::try_generated` with its own program's match arms.
fn fire_with<H: Heap, T: Tracer>(
    net: &mut Net<H>,
    book: &Book,
    t: &mut T,
    a: Port,
    b: Port,
    try_ref: &mut impl FnMut(&mut Net<H>, &Book, Port, Port) -> bool,
) {
    net.track_span = T::SPAN;
    if T::SPAN {
        let depth = 1 + port_depth(net, a).max(port_depth(net, b));
        net.redex_depth = depth;
        t.span(depth);
    }
    t.interaction(a, b);
    let is_ref = a.tag() == Tag::Ref || b.tag() == Tag::Ref;
    if !(is_ref && try_ref(net, book, a, b)) {
        interact(net, book, a, b);
    }
    t.live(net.heap.live());
    if net.redexes.is_empty() {
        release_literals(&net.store, &mut net.shared);
    }
}

/// As `step`, but gives `try_ref` first chance at a REF-headed redex. Returns `false` when the
/// queue is empty.
pub fn step_with<H: Heap, T: Tracer>(
    net: &mut Net<H>,
    book: &Book,
    t: &mut T,
    try_ref: &mut impl FnMut(&mut Net<H>, &Book, Port, Port) -> bool,
) -> bool {
    let Some((a, b)) = net.redexes.pop() else {
        return false;
    };
    fire_with(net, book, t, a, b, try_ref);
    true
}

/// As `reduce`, but gives `try_ref` first chance at every REF-headed redex before `interact` runs
/// the interpreter. `plans/straight-line-calls.md` step 7: a generated crate boots a program the
/// usual way (`boot`), then calls this with its generated dispatch instead of plain `reduce`.
pub fn reduce_with<H: Heap, T: Tracer>(
    net: &mut Net<H>,
    book: &Book,
    t: &mut T,
    mut try_ref: impl FnMut(&mut Net<H>, &Book, Port, Port) -> bool,
) {
    t.live(net.heap.live());
    while step_with(net, book, t, &mut try_ref) {}
}

/// Next redex that `step` would fire, without taking it.
pub fn peek_redex<H: Heap>(net: &Net<H>) -> Option<(Port, Port)> {
    net.redexes
        .shrink
        .last()
        .copied()
        .or_else(|| net.redexes.grow.last().copied())
}

// Enqueue a seed redex the same way `link` does, so unit tests hit shrink-first scheduling.
pub fn enqueue<H: Heap>(net: &mut Net<H>, a: Port, b: Port) {
    net.redexes.push(a, b);
}

// Move a template port into the heap, where template node i is at `addrs[i]`. Template VARs name
// template slots, so they move with their nodes.
fn relocate(p: Port, addrs: &[Addr]) -> Port {
    if p.tag() != Tag::Var {
        return shift(p, addrs);
    }
    let s = p.slot().0;
    let side = if s.is_multiple_of(2) {
        Side::L
    } else {
        Side::R
    };
    Port::var(Slot::new(addrs[(s / 2) as usize], side))
}

// Build a net that runs definition `id`, with its root wired to a fresh probe slot.
// Returns the net and the probe slot, where the result can be read after `reduce`.
pub fn boot(book: &Book, id: u32) -> (Net<VecHeap>, Slot) {
    let mut net = Net::<VecHeap>::default();
    let out = Slot::new(net.heap.alloc(), Side::L);
    net.expand(book, Port::new(Tag::Ref, 0, id), Port::var(out));
    (net, out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::net::{Def, GroupOp, NoTrace, Operations, Rule, TableRef, Tracer, Value, con};

    // Records the rule of each interaction, so tests can check shrink-first order.
    #[derive(Default)]
    struct Order(Vec<Rule>);

    impl Tracer for Order {
        fn interaction(&mut self, a: Port, b: Port) {
            self.0.push(Rule::of(a, b));
        }
    }

    #[test]
    fn shrink_redexes_fire_before_grow() {
        // Enqueue an annihilation, then an operate. A single LIFO stack would fire operate first.
        // Shrink-first must annihilate first.
        let mut net = Net::<VecHeap>::default();
        let out = Slot::new(net.heap.alloc(), Side::L);
        let a = net.heap.alloc();
        let b = net.heap.alloc();
        net.heap
            .set(Slot::new(a, Side::L), Port::var(Slot::new(b, Side::R)));
        net.heap
            .set(Slot::new(b, Side::R), Port::var(Slot::new(a, Side::L)));
        net.heap
            .set(Slot::new(b, Side::L), Port::val(Value::i32(5)));
        net.link(Port::var(Slot::new(a, Side::R)), Port::var(out));

        let ope = net.heap.alloc();
        let sink = net.heap.alloc();
        net.heap
            .set(Slot::new(ope, Side::L), Port::val(Value::i32(1)));
        net.wire(Slot::new(ope, Side::R), Slot::new(sink, Side::L));
        let add = Operations::Group(GroupOp::Add);
        let ope_port = Port::new(Tag::Ope, crate::net::ope_ext(add.code(), 0), ope.0);

        enqueue(
            &mut net,
            Port::comb(0, 0, a.0),
            Port::comb(0, 0, b.0),
        );
        enqueue(&mut net, Port::val(Value::i32(2)), ope_port);

        let mut order = Order::default();
        reduce(&mut net, &Book::default(), &mut order);
        assert_eq!(order.0.first(), Some(&Rule::Annihilate));
        assert!(order.0.contains(&Rule::Operate));
        assert_eq!(net.heap.get(out), Port::val(Value::i32(5)));
    }

    // Reduce `#a ~ $(#b out)` and return what lands on `out`.
    fn run_op(op: Operations, signed: bool, a: Value, b: Value) -> Value {
        let mut net = Net::<VecHeap>::default();
        let ope = net.heap.alloc();
        let out = net.heap.alloc(); // stands in for the rest of the net

        let out_slot = Slot::new(out, Side::L);
        let r_slot = Slot::new(ope, Side::R);
        net.heap.set(Slot::new(ope, Side::L), Port::val(b));
        net.heap.set(r_slot, Port::var(out_slot));
        net.heap.set(out_slot, Port::var(r_slot));

        let code = if signed { op.code_signed() } else { op.code() };
        let ope_port = Port::new(Tag::Ope, crate::net::ope_ext(code, 0), ope.0);
        enqueue(&mut net, Port::val(a), ope_port);
        reduce(&mut net, &Book::default(), &mut NoTrace);
        net.heap.get(out_slot).value()
    }

    #[test]
    fn ope_rule() {
        let add = Operations::Group(GroupOp::Add);
        let xor = Operations::Group(GroupOp::Xor);
        assert_eq!(
            run_op(add, false, Value::i32(3), Value::i32(4)),
            Value::i32(7)
        );
        assert_eq!(
            run_op(add, false, Value::i32(i32::MAX), Value::i32(1)),
            Value::i32(i32::MIN)
        );
        assert_eq!(
            run_op(add, false, Value::i32(-5), Value::i32(2)),
            Value::i32(-3)
        );
        assert_eq!(
            run_op(xor, false, Value::i32(0b1100), Value::i32(0b1010)),
            Value::i32(0b0110)
        );
        assert_eq!(
            run_op(xor, false, Value::bool(true), Value::bool(true)),
            Value::bool(false)
        );
    }

    // Short-circuit: principal-port value decides, other operand is erased (Spencer, 2026-11-12).
    // The other side is a CON; without short-circuit the staged OPE would meet it and panic.
    fn run_short(op: Operations, signed: bool, first: Value) -> Value {
        let mut net = Net::<VecHeap>::default();
        let ope = net.heap.alloc();
        let out = net.heap.alloc();
        let junk = net.heap.alloc(); // CON that must be erased, not reduced against the OPE
        let out_slot = Slot::new(out, Side::L);
        net.heap
            .set(Slot::new(junk, Side::L), Port::new(Tag::Era, 0, 0));
        net.heap
            .set(Slot::new(junk, Side::R), Port::new(Tag::Era, 0, 0));
        net.heap
            .set(Slot::new(ope, Side::L), Port::comb(0, 0, junk.0));
        net.heap
            .set(Slot::new(ope, Side::R), Port::var(out_slot));
        net.heap.set(out_slot, Port::var(Slot::new(ope, Side::R)));
        let code = if signed { op.code_signed() } else { op.code() };
        enqueue(
            &mut net,
            Port::val(first),
            Port::new(Tag::Ope, crate::net::ope_ext(code, 0), ope.0),
        );
        reduce(&mut net, &Book::default(), &mut NoTrace);
        net.heap.get(out_slot).value()
    }

    #[test]
    fn short_circuit_erases_the_other_operand() {
        assert_eq!(
            run_short(Operations::And, false, Value::bool(false)),
            Value::bool(false)
        );
        assert_eq!(
            run_short(Operations::Or, false, Value::bool(true)),
            Value::bool(true)
        );
        assert_eq!(
            run_short(Operations::Min, false, Value::u32(0)),
            Value::u32(0)
        );
        assert_eq!(
            run_short(Operations::And, false, Value::u32(0)),
            Value::u32(0)
        );
        assert_eq!(
            run_short(Operations::Or, false, Value::u32(u32::MAX)),
            Value::u32(u32::MAX)
        );
        // Non-deciding first values still need both operands: use the ordinary path.
        assert_eq!(
            run_op(Operations::And, false, Value::bool(true), Value::bool(false)),
            Value::bool(false)
        );
        assert_eq!(
            run_op(Operations::Min, false, Value::u32(3), Value::u32(5)),
            Value::u32(3)
        );
        // Signed min of 0 does not short-circuit (0 is not the least signed value).
        assert_eq!(
            run_op(Operations::Min, true, Value::i32(0), Value::i32(-1)),
            Value::i32(-1)
        );
        // Handle/String with deciding bits must not short-circuit (would drop the store ref).
        assert_eq!(
            Operations::And.short_circuit(false, Value::handle(crate::store::Handle::from_index(0))),
            None
        );
        assert_eq!(
            Operations::Or.short_circuit(
                false,
                Value::string(crate::store::Handle::from_index(u32::MAX))
            ),
            None
        );
    }

    #[test]
    fn comparisons_respect_the_ops_signed_bit() {
        assert_eq!(
            run_op(Operations::Lt, false, Value::i32(3), Value::i32(5)),
            Value::bool(true)
        );
        assert_eq!(
            run_op(Operations::Lt, false, Value::i32(5), Value::i32(3)),
            Value::bool(false)
        );
        // All-ones is below zero only when the op itself is signed.
        assert_eq!(
            run_op(Operations::Lt, true, Value::i32(-1), Value::i32(0)),
            Value::bool(true)
        );
        assert_eq!(
            run_op(Operations::Lt, false, Value::i32(-1), Value::i32(0)),
            Value::bool(false)
        );
        assert_eq!(
            run_op(Operations::Eq, false, Value::i32(-1), Value::i32(-1)),
            Value::bool(true)
        );
        assert_eq!(
            run_op(Operations::Eq, false, Value::bool(true), Value::bool(false)),
            Value::bool(false)
        );
        assert_eq!(
            run_op(Operations::Lt, false, Value::u32(1), Value::u32(u32::MAX)),
            Value::bool(true)
        );
    }

    // Run `v ~ ?[@zero @many](* out)` and read back what lands on `out`. @zero gives #10u, and
    // @many, the default, returns the value it receives.
    fn run_swi(v: &str) -> String {
        let src = format!(
            "@main = out & {v} ~ ?[@zero @many](* out)\n@zero = (* #10u)\n@many = (n (* n))"
        );
        let program = crate::syntax::load_str(&src).unwrap();
        let (mut net, out) = boot(&program.book, program.id("main").unwrap());
        reduce(&mut net, &program.book, &mut NoTrace);
        program.readback(&net, net.heap.get(out))
    }

    #[test]
    fn swi_bool() {
        // false is 0 and picks @zero. true is past the last plain branch, so the default gets it.
        assert_eq!(run_swi("#false"), "#10u");
        assert_eq!(run_swi("#true"), "#true");
    }

    #[test]
    fn swi_u32() {
        // The default receives the value unchanged: SWI does no arithmetic.
        assert_eq!(run_swi("#0u"), "#10u");
        assert_eq!(run_swi("#5u"), "#5u");
    }

    #[test]
    #[should_panic(expected = "ill-typed: SWI")]
    fn swi_i32_panics() {
        run_swi("#0");
    }

    // λx.x: a CON whose two aux ports are wired to each other.
    fn identity_lambda(net: &mut Net<VecHeap>) -> Port {
        let lam = net.heap.alloc();
        let (l, r) = (Slot::new(lam, Side::L), Slot::new(lam, Side::R));
        net.heap.set(l, Port::var(r));
        net.heap.set(r, Port::var(l));
        Port::comb(0, 0, lam.0)
    }

    // Reduce `(λx.x) #7` and return what lands on `out`. `lambda_first` picks the redex orientation.
    fn apply_identity(lambda_first: bool) -> Port {
        let mut net = Net::<VecHeap>::default();
        let out = Slot::new(net.heap.alloc(), Side::L);
        let lam = identity_lambda(&mut net);
        let app = con(&mut net, Port::val(Value::i32(7)), Port::var(out));
        let (a, b) = if lambda_first { (lam, app) } else { (app, lam) };
        enqueue(&mut net, a, b);
        reduce(&mut net, &Book::default(), &mut NoTrace);
        net.heap.get(out)
    }

    #[test]
    fn wire_between_aux_ports_of_one_dying_node() {
        assert_eq!(apply_identity(true), Port::val(Value::i32(7)));
        assert_eq!(apply_identity(false), Port::val(Value::i32(7)));
    }

    #[test]
    fn wire_between_aux_ports_of_both_dying_nodes() {
        // a = (x out) and b = (#5 y), with x wired to y. Annihilating gives #5 ~ x, x = y, y ~ out.
        let mut net = Net::<VecHeap>::default();
        let out = Slot::new(net.heap.alloc(), Side::L);
        let a = net.heap.alloc();
        let b = net.heap.alloc();
        net.heap
            .set(Slot::new(a, Side::L), Port::var(Slot::new(b, Side::R)));
        net.heap
            .set(Slot::new(b, Side::R), Port::var(Slot::new(a, Side::L)));
        net.heap
            .set(Slot::new(b, Side::L), Port::val(Value::i32(5)));
        net.link(Port::var(Slot::new(a, Side::R)), Port::var(out));

        enqueue(
            &mut net,
            Port::comb(0, 0, a.0),
            Port::comb(0, 0, b.0),
        );
        reduce(&mut net, &Book::default(), &mut NoTrace);
        assert_eq!(net.heap.get(out), Port::val(Value::i32(5)));
    }

    // A DUP at `level` whose outputs go to two probe slots. Returns the DUP's principal port and the probes.
    fn dup_to_probes(net: &mut Net<VecHeap>, level: u32) -> (Port, Slot, Slot) {
        let probes = net.heap.alloc();
        let dup = net.heap.alloc();
        let (o1, o2) = (Slot::new(probes, Side::L), Slot::new(probes, Side::R));
        net.wire(Slot::new(dup, Side::L), o1);
        net.wire(Slot::new(dup, Side::R), o2);
        assert!(level >= 1, "DUP levels start at 1; label 0 is a CON");
        (Port::comb(level, 0, dup.0), o1, o2)
    }

    #[test]
    fn dup_copies_number() {
        let mut net = Net::<VecHeap>::default();
        let (dup, o1, o2) = dup_to_probes(&mut net, 1);
        enqueue(&mut net, Port::val(Value::i32(5)), dup);
        reduce(&mut net, &Book::default(), &mut NoTrace);
        assert_eq!(net.heap.get(o1), Port::val(Value::i32(5)));
        assert_eq!(net.heap.get(o2), Port::val(Value::i32(5)));
    }

    #[test]
    fn dup_copies_pair() {
        let mut net = Net::<VecHeap>::default();
        let (dup, o1, o2) = dup_to_probes(&mut net, 1);
        let pair = con(&mut net, Port::val(Value::i32(1)), Port::val(Value::i32(2)));
        enqueue(&mut net, dup, pair);
        reduce(&mut net, &Book::default(), &mut NoTrace);

        let (c1, c2) = (net.heap.get(o1), net.heap.get(o2));
        assert_ne!(c1, c2);
        for c in [c1, c2] {
            assert!(c.is_con());
            assert_eq!(
                net.aux(c),
                (Port::val(Value::i32(1)), Port::val(Value::i32(2)))
            );
        }
    }

    // A DUP copies a constructor node like a CON, and each copy keeps the constructor's label.
    #[test]
    fn dup_copies_constructor() {
        use crate::net::{CTOR_BIT, label};
        let mut net = Net::<VecHeap>::default();
        let (dup, o1, o2) = dup_to_probes(&mut net, 1);
        let pair = con(&mut net, Port::val(Value::i32(1)), Port::val(Value::i32(2)));
        let ctor = Port::comb(CTOR_BIT | 3, 0, pair.payload());
        enqueue(&mut net, dup, ctor);
        reduce(&mut net, &Book::default(), &mut NoTrace);

        let (c1, c2) = (net.heap.get(o1), net.heap.get(o2));
        assert_ne!(c1, c2);
        for c in [c1, c2] {
            assert!(c.is_ctor());
            assert_eq!(label(c.ext()), CTOR_BIT | 3);
            assert_eq!(
                net.aux(c),
                (Port::val(Value::i32(1)), Port::val(Value::i32(2)))
            );
        }
    }

    #[test]
    fn dup_copies_identity_lambda() {
        // The lambda's aux ports are wired to each other, so the commuted DUP copies meet each
        // other and annihilate, leaving each copy wired to itself: two separate λx.x.
        let mut net = Net::<VecHeap>::default();
        let (dup, o1, o2) = dup_to_probes(&mut net, 1);
        let lam = identity_lambda(&mut net);
        enqueue(&mut net, dup, lam);
        reduce(&mut net, &Book::default(), &mut NoTrace);

        for o in [o1, o2] {
            let c = net.heap.get(o);
            assert!(c.is_con());
            let (l, r) = (Slot::new(c.addr(), Side::L), Slot::new(c.addr(), Side::R));
            assert_eq!(net.heap.get(l), Port::var(r));
            assert_eq!(net.heap.get(r), Port::var(l));
        }
    }

    #[test]
    fn dup_dup_different_levels_commute() {
        // DUP{1} copies DUP{2}(#1 #2): each output is its own DUP{2}(#1 #2).
        let mut net = Net::<VecHeap>::default();
        let (dup1, o1, o2) = dup_to_probes(&mut net, 1);
        let inner = net.heap.alloc();
        net.heap
            .set(Slot::new(inner, Side::L), Port::val(Value::i32(1)));
        net.heap
            .set(Slot::new(inner, Side::R), Port::val(Value::i32(2)));
        enqueue(&mut net, dup1, Port::new(Tag::Comb, 2, inner.0));
        reduce(&mut net, &Book::default(), &mut NoTrace);

        for o in [o1, o2] {
            let d = net.heap.get(o);
            assert_eq!((d.agent(), d.ext()), (crate::net::Agent::Dup, 2));
            assert_eq!(
                net.aux(d),
                (Port::val(Value::i32(1)), Port::val(Value::i32(2)))
            );
        }
    }

    #[test]
    fn dup_ope_superposes() {
        // Both orientations: with the OPE first, the OPE copies' redexes are queued after the
        // DUP copy that carries #3, so they would fire before #3 lands without the eager copy in commute.
        assert_eq!(
            superpose(false),
            (Port::val(Value::i32(7)), Port::val(Value::i32(8)))
        );
        assert_eq!(
            superpose(true),
            (Port::val(Value::i32(7)), Port::val(Value::i32(8)))
        );
    }

    // An OPE in stage 1 holding #3 (so "3 + _") meets DUP(#4 #5). Each copy of the OPE gets one
    // of the numbers, and the two results come out superposed in a DUP. Returns that DUP's outputs.
    fn superpose(ope_first: bool) -> (Port, Port) {
        let mut net = Net::<VecHeap>::default();
        let out = Slot::new(net.heap.alloc(), Side::L);
        let ope = net.heap.alloc();
        net.heap
            .set(Slot::new(ope, Side::L), Port::val(Value::i32(3)));
        net.wire(Slot::new(ope, Side::R), out);
        let dup = net.heap.alloc();
        net.heap
            .set(Slot::new(dup, Side::L), Port::val(Value::i32(4)));
        net.heap
            .set(Slot::new(dup, Side::R), Port::val(Value::i32(5)));

        let add = Operations::Group(GroupOp::Add);
        let ope_port = Port::new(Tag::Ope, crate::net::ope_ext(add.code(), 1), ope.0);
        let dup_port = Port::new(Tag::Comb, 1, dup.0);
        let (a, b) = if ope_first {
            (ope_port, dup_port)
        } else {
            (dup_port, ope_port)
        };
        enqueue(&mut net, a, b);
        reduce(&mut net, &Book::default(), &mut NoTrace);

        let result = net.heap.get(out);
        assert!(result.is_dup());
        net.aux(result)
    }

    #[test]
    fn dup_copies_ref_without_expanding() {
        let mut net = Net::<VecHeap>::default();
        let (dup, o1, o2) = dup_to_probes(&mut net, 1);
        let r = Port::new(Tag::Ref, 2, 9); // the Book is empty, so expanding would panic
        enqueue(&mut net, r, dup);
        reduce(&mut net, &Book::default(), &mut NoTrace);
        assert_eq!(net.heap.get(o1), r);
        assert_eq!(net.heap.get(o2), r);
    }

    #[test]
    fn relocate_maps_nodes_and_keeps_labels() {
        // Template node 0 landed at address 10 and node 1 at address 4: freed nodes are scattered.
        // There are no level offsets, so a DUP keeps its level and a REF is copied as it is.
        let addrs = [Addr(10), Addr(4)];
        assert_eq!(
            relocate(Port::new(Tag::Comb, 2, 0), &addrs),
            Port::new(Tag::Comb, 2, 10)
        );
        assert_eq!(
            relocate(Port::new(Tag::Ref, 0, 4), &addrs),
            Port::new(Tag::Ref, 0, 4)
        );
        assert_eq!(
            relocate(Port::comb(0, 0, 1), &addrs),
            Port::comb(0, 0, 4)
        );
        // Template slot 1 is node 0's R slot, and slot 2 is node 1's L slot.
        assert_eq!(
            relocate(Port::var(Slot(1)), &addrs),
            Port::var(Slot::new(Addr(10), Side::R))
        );
        assert_eq!(
            relocate(Port::var(Slot(2)), &addrs),
            Port::var(Slot::new(Addr(4), Side::L))
        );
        assert_eq!(
            relocate(Port::val(Value::i32(-1)), &addrs),
            Port::val(Value::i32(-1))
        );
        // A SWI keeps its table and moves to its node's address.
        let swi = |table, addr| Port::new(Tag::Swi, TableRef { table, children: 0, env_era: false }.ext(), addr);
        assert_eq!(relocate(swi(7, 0), &addrs), swi(7, 10));
        assert_eq!(relocate(swi(0, 1), &addrs), swi(0, 4));
    }

    #[test]
    fn ref_expands_identity() {
        // @id = λx.x, applied to #7.
        let id = Def {
            nodes: vec![(Port::var(Slot(1)), Port::var(Slot(0)))],
            redexes: Vec::new(),
            root: Port::comb(0, 0, 0),
        };
        let mut net = Net::<VecHeap>::default();
        let out = Slot::new(net.heap.alloc(), Side::L);
        let app = con(&mut net, Port::val(Value::i32(7)), Port::var(out));
        enqueue(&mut net, Port::new(Tag::Ref, 0, 0), app);
        reduce(
            &mut net,
            &Book {
                defs: vec![id],
                ..Book::default()
            },
            &mut NoTrace,
        );
        assert_eq!(net.heap.get(out), Port::val(Value::i32(7)));
    }

    #[test]
    fn ref_expands_body_redexes() {
        // @seven = #3 + #4, written as the redex `#3 ~ $(#4 root)`. Feeding it into `$(#1 out)` gives 8.
        let add = Operations::Group(GroupOp::Add);
        let seven = Def {
            nodes: vec![(Port::val(Value::i32(4)), Port::new(Tag::Era, 0, 0))], // aux R is the root wire
            redexes: vec![(
                Port::val(Value::i32(3)),
                Port::new(Tag::Ope, crate::net::ope_ext(add.code(), 0), 0),
            )],
            root: Port::var(Slot(1)),
        };
        let mut net = Net::<VecHeap>::default();
        let out = Slot::new(net.heap.alloc(), Side::L);
        let consumer = net.heap.alloc();
        net.heap
            .set(Slot::new(consumer, Side::L), Port::val(Value::i32(1)));
        net.wire(Slot::new(consumer, Side::R), out);

        let consumer_port = Port::new(Tag::Ope, crate::net::ope_ext(add.code(), 0), consumer.0);
        enqueue(&mut net, Port::new(Tag::Ref, 0, 0), consumer_port);
        reduce(
            &mut net,
            &Book {
                defs: vec![seven],
                ..Book::default()
            },
            &mut NoTrace,
        );
        assert_eq!(net.heap.get(out), Port::val(Value::i32(8)));
    }

    #[test]
    fn handle_dup_bumps_and_era_frees() {
        let mut net = Net::<VecHeap>::default();
        let h = net.alloc_handle(vec![10, 20, 30]);
        let id = Handle::from_index(h.payload());
        assert_eq!(net.store.refs(id), 1);
        assert_eq!(net.store.live(), 1);

        // DUP the handle onto two probes, then erase both. The object must go.
        let (dup, o1, o2) = dup_to_probes(&mut net, 1);
        enqueue(&mut net, h, dup);
        reduce(&mut net, &Book::default(), &mut NoTrace);
        assert_eq!(net.store.refs(id), 2);
        assert_eq!(net.heap.get(o1), h);
        assert_eq!(net.heap.get(o2), h);

        let (p1, p2) = (net.heap.get(o1), net.heap.get(o2));
        // Clear the probes so they don't hold dangling handle ports after erase.
        net.heap.set(o1, Port::new(Tag::Era, 0, 0));
        net.heap.set(o2, Port::new(Tag::Era, 0, 0));
        enqueue(&mut net, Port::new(Tag::Era, 0, 0), p1);
        enqueue(&mut net, Port::new(Tag::Era, 0, 0), p2);
        reduce(&mut net, &Book::default(), &mut NoTrace);
        assert_eq!(net.store.live(), 0);
    }

    #[test]
    fn handle_left_in_result_stays_alive() {
        let mut net = Net::<VecHeap>::default();
        let h = net.alloc_handle(vec![1]);
        let id = Handle::from_index(h.payload());
        let out = Slot::new(net.heap.alloc(), Side::L);
        net.link(h, Port::var(out));
        reduce(&mut net, &Book::default(), &mut NoTrace);
        assert_eq!(net.heap.get(out), h);
        assert_eq!(net.store.refs(id), 1);
        assert_eq!(net.store.data(id), vec![1]);
        // The result still holds the handle; releasing it frees the object.
        net.erase_val(h);
        assert_eq!(net.store.live(), 0);
    }

    #[test]
    fn write_handle_returns_same_address_when_unique() {
        let mut net = Net::<VecHeap>::default();
        let h = Handle::from_index(net.alloc_handle(vec![1, 2]).payload());
        let out = net.write_handle(h, |d| d[0] = 9);
        assert_eq!(out.handle(), h);
        assert_eq!(net.store.data(h), vec![9, 2]);
        net.store.release(h);
    }

    #[test]
    fn write_handle_returns_new_address_when_shared() {
        let mut net = Net::<VecHeap>::default();
        let h = Handle::from_index(net.alloc_handle(vec![1, 2]).payload());
        net.store.bump(h);
        let fresh = net.write_handle(h, |d| d[0] = 9);
        assert_ne!(fresh.handle(), h);
        assert_eq!(net.store.data(fresh.handle()), vec![9, 2]);
        assert_eq!(net.store.data(h), vec![1, 2]);
        net.store.release(h);
        net.store.release(fresh.handle());
    }

    #[test]
    fn array_push_pop_get() {
        // new(2, 7) → [7,7]; push 9 → [7,7,9]; get 2 → 9 (consumes the array).
        let src = "
@main = out
  & #2u ~ $(.NW #7u a)
  & a ~ $(.PH #9u b)
  & b ~ $(.GT #2u out)
";
        let program = crate::syntax::load_str(src).unwrap();
        let (mut net, slot) = boot(&program.book, program.id("main").unwrap());
        reduce(&mut net, &program.book, &mut NoTrace);
        assert_eq!(net.heap.get(slot), Port::val(Value::u32(9)));
        assert_eq!(net.store.live(), 0);
    }

    #[test]
    fn array_pop_returns_pair() {
        // new → push 3 → push 5 → pop → CON(5, handle); root takes 5, erase rest via len.
        let src = "
@main = out
  & #0u ~ $(.NW #0u a)
  & a ~ $(.PH #3u b)
  & b ~ $(.PH #5u c)
  & c ~ $(.PP #0u p)
  & p ~ (out h)
  & h ~ $(.LN #0u n)
  & n ~ *
";
        let program = crate::syntax::load_str(src).unwrap();
        let (mut net, slot) = boot(&program.book, program.id("main").unwrap());
        reduce(&mut net, &program.book, &mut NoTrace);
        assert_eq!(net.heap.get(slot), Port::val(Value::u32(5)));
        assert_eq!(net.store.live(), 0);
    }
}
