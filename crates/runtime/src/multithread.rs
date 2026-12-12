//! The multithreaded runtime. Worker threads share one heap of atomic slots and pass redexes to each
//! other. The interaction rules are the shared ones in `net::interact`. What differs from the
//! single-threaded runtime is how wires are stored and linked, how memory is handed out, and the
//! scheduler.
//!
//! **Wires.** As in HVM2, each wire is a cell in a separate `vars` array, and both of its ends hold
//! VAR(cell). A cell starts empty. Linking one end of a wire to a port swaps the port into the cell.
//! If the cell was empty, the port waits there for the other end. If the other end got there first,
//! its port comes back out, and the two are linked. The swap is atomic, so two threads finishing the
//! same wire from both ends can't lose it. The single-threaded trick of writing into the slot at the
//! other end is not safe here, because that slot may belong to a node another thread is consuming.
//!
//! **Ownership.** A redex is owned by the thread that pops it, and so are its two nodes: their
//! principal ports appear nowhere else. Only the owner touches their slots, so slot accesses can be
//! relaxed. Threads meet in the wire cells and in per-worker steal bags (atomic pointer exchange).
//!
//! **Memory.** The heap has a fixed size, chosen up front. Each worker keeps free lists of nodes and
//! wire cells, and takes fresh ones from a chunk of the shared heap when its lists are empty. A rule
//! frees the nodes it consumes, and a wire cell is freed by whichever end arrives second, so memory
//! tracks the size of the live net. A worker only reuses memory from its own chunks. Memory it frees
//! from another worker's chunk goes back to that worker through a locked inbox. That is rare (about
//! 0.1% of frees in fib), but it matters: reusing another worker's memory puts two threads on one
//! cache line (false sharing), and because free lists are last-in-first-out, those few nodes get
//! reused constantly. Free lists are per worker, so one worker can hold free memory while another
//! runs out; nothing rebalances them yet.
//!
//! **Scheduling.** Each worker has two redex stacks: shrinking rules (erasure, annihilation) and
//! the rest. It always pops from the shrink stack first, so peak live nodes stay lower. Redexes a
//! worker creates go only onto its own stacks (`link`). When another worker is idle, `share`
//! publishes the older half of *growing* redexes into this worker's steal bag via `AtomicPtr` swap
//! (HVM-style; Spencer, 2026-11-13) — newest grow and all shrinking stay local. A dry worker steals
//! by exchanging `null` for another worker's bag (or its own), re-classifies each redex, or parks.
//! A thin mutex exists only for Condvar parking, never for redex transfer. Reduction ends when no
//! worker is busy and every steal bag is empty. Chase–Lev deques are a later experiment.

use std::collections::HashSet;
use std::fmt;
use std::ptr;
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicPtr, AtomicU32, AtomicU64, AtomicUsize, Ordering::*};
use std::sync::{Condvar, Mutex, PoisonError};
use std::thread;
use std::time::Instant;

use crate::native::{FusedPlan, MAX_PATTERN, NativeDef, Place, Step, Wires};
use crate::net::{
    Addr, Book, Callers, Fused, Fusion, Kind, Machine, Port, RedexQueues, Side, Slot, Tag, Value, bind_call, interact,
    intern_literal, release_literals, shift,
};
use crate::store::{Handle, Store, Unique};

// An empty wire cell. This is VAR(0), and cell 0 is never handed out, so it never names a real wire.
const NONE: Port = Port(0);

// The most nodes, or cells, a worker takes from the shared heap at a time. Small heaps use smaller
// chunks, so a few workers can't claim the whole heap between them.
const CHUNK: u64 = 1 << 12;

// Memory freed by other workers, waiting to go back to the worker whose chunk it came from.
#[derive(Default)]
struct Inbox {
    nodes: Vec<Addr>,
    cells: Vec<u64>,
}

/// One worker's publish cell: a bag of grow redexes taken by `swap(null)` (HVM-style steal).
struct StealSlot {
    bag: AtomicPtr<Vec<(Port, Port)>>,
}

impl Default for StealSlot {
    fn default() -> Self {
        Self { bag: AtomicPtr::new(ptr::null_mut()) }
    }
}

impl StealSlot {
    fn take(&self) -> Option<Vec<(Port, Port)>> {
        let p = self.bag.swap(ptr::null_mut(), AcqRel);
        if p.is_null() {
            None
        } else {
            Some(unsafe { *Box::from_raw(p) })
        }
    }

    // Owner-only: merge any bag still sitting here, then store. Between take and store a thief
    // may observe null; they will retry or park, and the notify after publish wakes them.
    fn publish(&self, mut bag: Vec<(Port, Port)>) {
        if let Some(prev) = self.take() {
            bag.extend(prev);
        }
        if bag.is_empty() {
            return;
        }
        self.bag.store(Box::into_raw(Box::new(bag)), Release);
    }
}

/// Where an 8-thread run spends time outside `interact` (runtime-notes §11.6).
/// Collected when [`Runtime::run_profiled`] is used; cheap atomics, plus `Instant` only when parking
/// or when the store times lock waits (D2).
#[derive(Clone, Debug, Default)]
pub struct MtProfile {
    pub interactions: u64,
    pub wait_ns: u64,     // time blocked in Condvar::wait (idle park)
    pub store_wait_ns: u64, // time blocked in the array/string store mutex
    pub store_locks: u64,   // store mutex acquisitions
    pub shares: u64,      // times a worker published older grow to its steal bag
    pub steals: u64,      // successful bag takes
    pub steal_misses: u64, // refill scans that found nothing before parking / ending
    pub waits: u64,       // Condvar waits
    pub per_worker: Vec<u64>,
}

impl fmt::Display for MtProfile {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        writeln!(f, "interactions {:>12}", self.interactions)?;
        writeln!(
            f,
            "park wait   {:>12.2?}  ({} wakes)",
            std::time::Duration::from_nanos(self.wait_ns),
            self.waits
        )?;
        writeln!(
            f,
            "store wait  {:>12.2?}  ({} locks)",
            std::time::Duration::from_nanos(self.store_wait_ns),
            self.store_locks
        )?;
        writeln!(
            f,
            "steal       {:>12}  ({} misses, {} publishes)",
            self.steals, self.steal_misses, self.shares
        )?;
        write!(f, "per worker  ")?;
        for (i, n) in self.per_worker.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{n}")?;
        }
        Ok(())
    }
}

// Shared counters filled by workers when `Runtime::profile` is true.
#[derive(Default)]
struct ProfileAcc {
    wait_ns: AtomicU64,
    shares: AtomicU64,
    steals: AtomicU64,
    steal_misses: AtomicU64,
    waits: AtomicU64,
}

pub struct Runtime<'b> {
    book: &'b Book,
    /// Wire maps per definition. Taken from `book.native` when present, else numbered here.
    wires: Vec<Wires>,
    nodes: Vec<AtomicU64>, // two slots per node
    vars: Vec<AtomicU64>,  // one cell per wire
    next_node: AtomicU64,
    next_var: AtomicU64,
    chunk: u64,
    node_owner: Vec<AtomicU32>, // which worker took each chunk of nodes
    cell_owner: Vec<AtomicU32>, // which worker took each chunk of cells
    inboxes: Vec<Mutex<Inbox>>, // indexed by worker id
    root: u64,                  // the cell holding the result, set by `run`
    /// Per-worker steal bags (HVM-style atomic exchange). Sized at the start of each `run`.
    steal: Vec<StealSlot>,
    n_workers: usize,
    busy: AtomicUsize, // workers reducing rather than parked
    /// Mutex exists only so Condvar can park idle workers — never held while transferring redexes.
    park: Mutex<()>,
    wake: Condvar,
    waiting: AtomicUsize,
    stopped: AtomicBool,   // set when a worker panics, so the others stop too
    live_nodes: AtomicI64, // updated when a worker finishes
    live_cells: AtomicI64,
    fused: Mutex<Fused>, // interactions fusions did in place, summed when workers finish
    pub store: Store, // reference-counted objects behind handle VALs; shared by every worker
    // Literal index → store handle. The map owns one reference for the length of the run, so a later
    // expansion still finds the object after the net has dropped its copies. Cleared at the end of
    // `run`, and again at the start, so a second `run` cannot bump a freed slot.
    literals: Mutex<std::collections::HashMap<u32, Handle>>,
    profile: bool,
    profile_acc: ProfileAcc,
    // Which fusions to do; all by default.
    pub fusion: Fusion,
    // Straight-line-calls step 4/5: see the single-threaded `Net`'s fields of the same names.
    pub test_generated_fib_n: Option<u32>,
    pub test_generated_fused: Option<u32>,
    /// Straight-line-calls step 8: a whole-program generated dispatch (`net::codegen::
    /// generate_dispatch_fn`'s output), given first chance at a REF-headed redex before `interact`
    /// runs, the same way `singlethread::reduce_with`'s `try_ref` does. `pub(crate)`, not `pub`: this
    /// is the equivalence test's hook, not part of `host --emit-rs`'s contract (step 7 scoped that to
    /// the single-threaded runtime only). A plain `fn` pointer, not a closure, because every worker
    /// thread reads it through `&Runtime` — set it with a path to a generated `try_ref_*` function
    /// (e.g. `dispatch::try_ref_fib`); the compiler infers `M = Worker` from this field's type.
    pub(crate) try_ref: Option<TryRef>,
}

/// A generated whole-program dispatch, as `Runtime::try_ref` stores it (see that field's doc).
pub(crate) type TryRef = fn(&mut Worker<'_>, &Book, Port, Port) -> bool;

impl<'b> Runtime<'b> {
    // A runtime for `book` with room for `nodes` nodes, and as many wire cells as node slots.
    pub fn new(book: &'b Book, nodes: usize) -> Runtime<'b> {
        let atomics = |n: usize| (0..n).map(|_| AtomicU64::new(0)).collect();
        let chunk = (nodes as u64 / 64).clamp(1, CHUNK);
        let owners = |n: usize| {
            (0..n / chunk as usize + 1)
                .map(|_| AtomicU32::new(0))
                .collect()
        };
        let wires = if book.native.len() == book.defs.len() {
            book.native.iter().map(|n| n.wires.clone()).collect()
        } else {
            book.defs.iter().map(Wires::number).collect()
        };
        Runtime {
            book,
            wires,
            nodes: atomics(nodes * 2),
            vars: atomics(nodes * 2),
            next_node: AtomicU64::new(0),
            next_var: AtomicU64::new(1), // cell 0 is NONE
            chunk,
            node_owner: owners(nodes),
            cell_owner: owners(nodes * 2),
            inboxes: Vec::new(),
            root: 0,
            steal: Vec::new(),
            n_workers: 0,
            busy: AtomicUsize::new(0),
            park: Mutex::new(()),
            wake: Condvar::new(),
            waiting: AtomicUsize::new(0),
            stopped: AtomicBool::new(false),
            live_nodes: AtomicI64::new(0),
            live_cells: AtomicI64::new(0),
            fused: Mutex::new(Fused::default()),
            store: Store::default(),
            literals: Mutex::new(std::collections::HashMap::new()),
            profile: false,
            profile_acc: ProfileAcc::default(),
            fusion: Fusion::ALL,
            test_generated_fib_n: None,
            test_generated_fused: None,
            try_ref: None,
        }
    }

    // Allocate a handle with one reference and return its VAL port.
    pub fn alloc_handle(&self, data: Vec<u32>) -> Port {
        Port::val(Value::handle(self.store.alloc(data).handle()))
    }

    // Reduce definition `id` to normal form with `threads` workers. Returns the number of interactions.
    //
    // A second call drops the previous result. Handles it still held are released, the literal map
    // is cleared, and the heap cursors start over, so the same `Runtime` can run again.
    pub fn run(&mut self, id: u32, threads: usize) -> u64 {
        self.run_inner(id, threads, false).0
    }

    /// Like [`Self::run`], but also returns steal / park counters (§11.6).
    pub fn run_profiled(&mut self, id: u32, threads: usize) -> (u64, MtProfile) {
        self.run_inner(id, threads, true)
    }

    fn run_inner(&mut self, id: u32, threads: usize, profile: bool) -> (u64, MtProfile) {
        assert!(threads > 0, "need at least one thread");
        self.forget_previous_run();
        self.profile = profile;
        self.profile_acc = ProfileAcc::default();
        // D2: time store-mutex waits only under `--profile` (Instant on every get/set otherwise).
        self.store.set_time_locks(profile);
        self.inboxes = (0..threads).map(|_| Mutex::default()).collect();
        self.steal = (0..threads).map(|_| StealSlot::default()).collect();
        self.n_workers = threads;
        self.busy.store(threads, Relaxed);
        self.waiting.store(0, Relaxed);
        // Boot: expand the definition against a fresh root cell. The boot worker uses id 0, so worker 0
        // inherits the memory it took. Seed sits in steal bag 0 for the first thief (often worker 0).
        let (root, seed) = {
            let mut w = Worker::new(self, 0);
            let root = w.alloc_cell();
            w.expand(self.book, Port::new(Tag::Ref, 0, id), Port::var(Slot(root)));
            (root, w.redexes.take_all())
        };
        self.root = root;
        if !seed.is_empty() {
            self.steal[0].publish(seed);
        }

        let rt = &*self;
        let per_worker = thread::scope(|s| {
            let workers: Vec<_> = (0..threads)
                .map(|id| s.spawn(move || work(rt, id as u32)))
                .collect();
            // Re-raise a worker's panic (such as running out of memory) with its own message.
            workers
                .into_iter()
                .map(|w| w.join().unwrap_or_else(|e| std::panic::resume_unwind(e)))
                .collect::<Vec<_>>()
        });
        let interactions = per_worker.iter().sum();
        self.drop_steal_bags();
        self.settle_root();
        // The map's references kept literals alive for this run. The result keeps its own.
        release_literals(&self.store, self.literals.get_mut().unwrap());
        let profile = MtProfile {
            interactions,
            wait_ns: self.profile_acc.wait_ns.load(Relaxed),
            store_wait_ns: self.store.lock_wait_ns(),
            store_locks: self.store.lock_acquires(),
            shares: self.profile_acc.shares.load(Relaxed),
            steals: self.profile_acc.steals.load(Relaxed),
            steal_misses: self.profile_acc.steal_misses.load(Relaxed),
            waits: self.profile_acc.waits.load(Relaxed),
            per_worker,
        };
        self.store.set_time_locks(false);
        self.profile = false;
        (interactions, profile)
    }

    fn drop_steal_bags(&mut self) {
        for slot in &self.steal {
            drop(slot.take());
        }
    }

    // Drop everything the previous `run` left behind: handles still reachable from the result, the
    // literal map's own refs, and the allocation cursors. Freed nodes keep stale slot bits, so this
    // walks from the result instead of scanning the heap. The next `run` then starts from an empty
    // store, apart from handles allocated with `alloc_handle` and never placed in the net.
    fn forget_previous_run(&mut self) {
        let nodes = self.next_node.load(Relaxed) as usize;
        let cells = self.next_var.load(Relaxed) as usize;
        if self.root != 0 {
            let result = self.result();
            let (mut seen_nodes, mut seen_cells) = (HashSet::new(), HashSet::new());
            self.release_port(result, &mut seen_nodes, &mut seen_cells);
        }
        release_literals(&self.store, self.literals.get_mut().unwrap());
        for slot in self.nodes.iter().take(nodes * 2) {
            slot.store(0, Relaxed);
        }
        for cell in self.vars.iter().take(cells).skip(1) {
            cell.store(NONE.0, Relaxed); // cell 0 is always NONE
        }
        self.next_node.store(0, Relaxed);
        self.next_var.store(1, Relaxed); // cell 0 stays NONE
        self.live_nodes.store(0, Relaxed);
        self.live_cells.store(0, Relaxed);
        *self.fused.get_mut().unwrap() = Fused::default();
        self.stopped.store(false, Relaxed);
        self.waiting.store(0, Relaxed);
        self.busy.store(0, Relaxed);
        self.drop_steal_bags();
        self.steal.clear();
        self.n_workers = 0;
        self.root = 0;
    }

    // Release each handle the abandoned result still holds. One VAL port is one reference.
    fn release_port(
        &self,
        mut p: Port,
        seen_nodes: &mut HashSet<u32>,
        seen_cells: &mut HashSet<u64>,
    ) {
        while p.tag() == Tag::Var {
            let cell = p.slot().0;
            if !seen_cells.insert(cell) {
                return;
            }
            let next = Port(self.vars[cell as usize].load(Relaxed));
            if next == NONE {
                return;
            }
            p = next;
        }
        if p.tag() == Tag::Val {
            if let Some(h) = p.value().as_stored() {
                self.store.release(h);
            }
            return;
        }
        if p.is_node() && seen_nodes.insert(p.addr().0) {
            let l = self.slot(Slot::new(p.addr(), Side::L));
            let r = self.slot(Slot::new(p.addr(), Side::R));
            self.release_port(l, seen_nodes, seen_cells);
            self.release_port(r, seen_nodes, seen_cells);
        }
    }

    // The root's other end is outside the net, so depending on the order wires completed, a chain of
    // cells can be left between the root and the result. Every worker has finished, so follow it and
    // free those cells.
    fn settle_root(&mut self) {
        let root = &self.vars[self.root as usize];
        let mut p = Port(root.load(Relaxed));
        while p.tag() == Tag::Var {
            let cell = &self.vars[p.slot().0 as usize];
            let next = Port(cell.load(Relaxed));
            if next == NONE {
                break; // a wire into the result itself, still in use
            }
            cell.store(NONE.0, Relaxed);
            self.live_cells.fetch_sub(1, Relaxed);
            p = next;
        }
        root.store(p.0, Relaxed);
    }

    // What the root is wired to, after `run`.
    pub fn result(&self) -> Port {
        self.resolve(Port::var(Slot(self.root)))
    }

    // Nodes and wire cells allocated and not yet freed, after `run`. The root cell stays live, and so
    // do the nodes and wires of the result.
    pub fn live_nodes(&self) -> i64 {
        self.live_nodes.load(Relaxed)
    }

    // How many interactions fusions did in place in the last run (runtime-notes §5, "Fused calls").
    pub fn fused(&self) -> Fused {
        *self.fused.lock().unwrap()
    }

    pub fn live_cells(&self) -> i64 {
        self.live_cells.load(Relaxed)
    }

    // The port in an aux slot.
    pub fn slot(&self, slot: Slot) -> Port {
        Port(self.nodes[slot.0 as usize].load(Relaxed))
    }

    // Follow a VAR through cells that already hold a port, to the port waiting at the other end.
    pub fn resolve(&self, mut p: Port) -> Port {
        while p.tag() == Tag::Var {
            let next = Port(self.vars[p.slot().0 as usize].load(Acquire));
            if next == NONE {
                break;
            }
            p = next;
        }
        p
    }

    // Stop every worker. Called when a worker panics, so the others don't wait for it forever.
    fn stop(&self) {
        self.stopped.store(true, Release);
        let _g = self.park.lock().unwrap_or_else(PoisonError::into_inner);
        self.wake.notify_all();
    }
}

// One thread's state: its own redexes, its free lists, and the chunks of heap it allocates from.
pub(crate) struct Worker<'a> {
    rt: &'a Runtime<'a>,
    id: u32,
    redexes: RedexQueues,
    free_nodes: Vec<Addr>,
    free_cells: Vec<u64>,
    nodes: (u64, u64), // next fresh node, end of chunk
    vars: (u64, u64),  // next fresh cell, end of chunk
    addrs: Vec<Addr>,  // scratch space for `expand`
    cells: Vec<u64>,   // scratch space for `expand`
    live_nodes: i64,   // allocated minus freed by this worker; added to the runtime's count on drop
    live_cells: i64,
    fused: Fused,
    interactions: u64,
}

impl Drop for Worker<'_> {
    fn drop(&mut self) {
        // A worker is dropped while panicking when its thread panics: on an ill-typed redex, or
        // out of memory. It still counts as busy, so stop the others, or they wait for it forever.
        if thread::panicking() {
            self.rt.stop();
        }
        self.rt.live_nodes.fetch_add(self.live_nodes, Relaxed);
        self.rt.live_cells.fetch_add(self.live_cells, Relaxed);
        self.rt.fused.lock().unwrap().add(self.fused);
    }
}

fn work(rt: &Runtime, id: u32) -> u64 {
    let mut w = Worker::new(rt, id);
    loop {
        while let Some((a, b)) = w.redexes.pop() {
            if rt.stopped.load(Relaxed) {
                return w.interactions;
            }
            // Straight-line-calls step 8: give the runtime's generated dispatch (if any) first
            // chance at a REF-headed redex, the same way `singlethread::reduce_with` does.
            let is_ref = a.tag() == Tag::Ref || b.tag() == Tag::Ref;
            let handled = is_ref
                && match rt.try_ref {
                    Some(f) => f(&mut w, rt.book, a, b),
                    None => false,
                };
            if !handled {
                interact(&mut w, rt.book, a, b);
            }
            w.interactions += 1;
            // Only growing work is published; need at least two grow redexes so half is non-empty.
            if w.redexes.grow.len() >= 2 && rt.waiting.load(Relaxed) > 0 {
                w.share();
            }
        }
        if !w.refill() {
            return w.interactions;
        }
    }
}

impl<'a> Worker<'a> {
    fn new(rt: &'a Runtime<'a>, id: u32) -> Worker<'a> {
        Worker {
            rt,
            id,
            redexes: RedexQueues::default(),
            free_nodes: Vec::new(),
            free_cells: Vec::new(),
            nodes: (0, 0),
            vars: (0, 0),
            addrs: Vec::new(),
            cells: Vec::new(),
            live_nodes: 0,
            live_cells: 0,
            fused: Fused::default(),
            interactions: 0,
        }
    }

    // Publish the older half of growing redexes into this worker's steal bag. Shrinking stays local.
    fn share(&mut self) {
        let bag = self.redexes.take_older_grow();
        if bag.is_empty() {
            return;
        }
        self.rt.steal[self.id as usize].publish(bag);
        if self.rt.profile {
            self.rt.profile_acc.shares.fetch_add(1, Relaxed);
        }
        if self.rt.waiting.load(Relaxed) > 0 {
            let _g = self.rt.park.lock().unwrap();
            self.rt.wake.notify_one();
        }
    }

    // Try to take any steal bag, starting at `from`, wrapping around. Returns true if local queues
    // were filled.
    fn steal_any(&mut self, from: usize) -> bool {
        let n = self.rt.n_workers;
        for i in 0..n {
            let v = (from + i) % n;
            if let Some(bag) = self.rt.steal[v].take() {
                for (a, b) in bag {
                    self.redexes.push(a, b);
                }
                if self.rt.profile {
                    self.rt.profile_acc.steals.fetch_add(1, Relaxed);
                }
                return true;
            }
        }
        false
    }

    // Out of local redexes: steal a bag, or park until work appears / the run ends.
    // Returns false when reduction is over: nobody busy and every steal bag empty.
    fn refill(&mut self) -> bool {
        let rt = self.rt;
        let from = self.id as usize;
        if self.steal_any(from) {
            return true;
        }
        if rt.profile {
            rt.profile_acc.steal_misses.fetch_add(1, Relaxed);
        }
        rt.busy.fetch_sub(1, AcqRel);
        loop {
            if rt.stopped.load(Acquire) {
                return false;
            }
            // Race: a bag may have appeared after the miss and before we dropped busy.
            if self.steal_any(from) {
                rt.busy.fetch_add(1, AcqRel);
                return true;
            }
            if rt.busy.load(Acquire) == 0 {
                // Last check: bags still empty, every worker idle → done. Wake parkers so they exit.
                if self.steal_any(from) {
                    rt.busy.fetch_add(1, AcqRel);
                    return true;
                }
                let _g = rt.park.lock().unwrap();
                rt.wake.notify_all();
                return false;
            }
            let mut guard = rt.park.lock().unwrap();
            // Re-check under the park lock so a notify between steal_any and wait is not lost.
            if rt.stopped.load(Acquire) {
                return false;
            }
            if self.steal_any(from) {
                drop(guard);
                rt.busy.fetch_add(1, AcqRel);
                return true;
            }
            if rt.busy.load(Acquire) == 0 {
                rt.wake.notify_all();
                return false;
            }
            rt.waiting.fetch_add(1, Relaxed);
            let t_wait = rt.profile.then(Instant::now);
            guard = rt.wake.wait(guard).unwrap();
            if let Some(t0) = t_wait {
                rt.profile_acc
                    .wait_ns
                    .fetch_add(t0.elapsed().as_nanos() as u64, Relaxed);
                rt.profile_acc.waits.fetch_add(1, Relaxed);
            }
            drop(guard);
            rt.waiting.fetch_sub(1, Relaxed);
        }
    }

    // Take a fresh entry from a chunk, grabbing a new chunk from `next` when it runs out, and
    // recording in `owners` that this worker owns it.
    fn fresh(
        &self,
        chunk: &mut (u64, u64),
        next: &AtomicU64,
        owners: &[AtomicU32],
        capacity: usize,
        what: &str,
    ) -> u64 {
        if chunk.0 == chunk.1 {
            let size = self.rt.chunk;
            let start = next.fetch_add(size, Relaxed);
            if start + size > capacity as u64 {
                panic!(
                    "out of {what}: the heap was sized for {} nodes; try a larger --nodes",
                    self.rt.nodes.len() / 2
                );
            }
            owners[(start / size) as usize].store(self.id, Relaxed);
            *chunk = (start, start + size);
        }
        chunk.0 += 1;
        chunk.0 - 1
    }

    // Move memory other workers returned into this worker's free lists. Called only when a chunk
    // runs out, so the inbox lock is rarely taken.
    fn collect_returns(&mut self) {
        let mut inbox = self.rt.inboxes[self.id as usize].lock().unwrap();
        self.free_nodes.append(&mut inbox.nodes);
        self.free_cells.append(&mut inbox.cells);
    }

    fn alloc_cell(&mut self) -> u64 {
        self.live_cells += 1;
        if self.free_cells.is_empty() && self.vars.0 == self.vars.1 {
            self.collect_returns();
        }
        if let Some(cell) = self.free_cells.pop() {
            return cell;
        }
        let mut chunk = self.vars;
        let cell = self.fresh(
            &mut chunk,
            &self.rt.next_var,
            &self.rt.cell_owner,
            self.rt.vars.len(),
            "wire cells",
        );
        self.vars = chunk;
        cell
    }

    // Both ends of the wire have arrived, so nothing refers to its cell any more.
    fn free_cell(&mut self, cell: u64) {
        self.rt.vars[cell as usize].store(NONE.0, Relaxed);
        self.live_cells -= 1;
        let owner = self.rt.cell_owner[(cell / self.rt.chunk) as usize].load(Relaxed);
        if owner == self.id {
            self.free_cells.push(cell);
        } else {
            self.rt.inboxes[owner as usize]
                .lock()
                .unwrap()
                .cells
                .push(cell);
        }
    }

    // `p` is a port this worker owns. If it is the end of a wire whose other end already left a port
    // in the cell, take that port instead, and free the cell. Without this, chains of half-used
    // cells pile up, for example in front of the root. The other end never touches a cell again
    // after filling it, so a plain load is enough.
    fn enter(&mut self, mut p: Port) -> Port {
        while p.tag() == Tag::Var {
            let cell = p.slot().0;
            let next = Port(self.rt.vars[cell as usize].load(Acquire));
            if next == NONE {
                break;
            }
            self.free_cell(cell);
            p = next;
        }
        p
    }

    // Expand a call that does not fuse by walking the definition's flat plan (`native::Flat`), as
    // the single-threaded `expand_flat` does. Here a wire is a cell: both of its ends, whether in a
    // slot, at a redex side or at the root, hold `VAR(cell)`.
    fn expand_flat(
        &mut self,
        book: &Book,
        native: &NativeDef,
        other: Port,
        addrs: &mut Vec<Addr>,
        cells: &mut Vec<u64>,
    ) {
        let flat = &native.flat;
        addrs.clear();
        for _ in 0..native.n_nodes {
            addrs.push(self.alloc());
        }
        cells.clear();
        for _ in 0..native.wires.count {
            let c = self.alloc_cell();
            cells.push(c);
        }
        let slot = |i: u32| Slot::new(addrs[i as usize / 2], if i.is_multiple_of(2) { Side::L } else { Side::R });
        let wire = |w: u32| Port::var(Slot(cells[w as usize]));
        for &(i, p) in &flat.nodes {
            self.set_aux(slot(i), shift(p, addrs));
        }
        for &(i, p) in &flat.constants {
            self.set_aux(slot(i), p);
        }
        for &(i, p) in &flat.strings {
            let p = self.realize(book, p);
            self.set_aux(slot(i), p);
        }
        for &(w, a, b) in &flat.pairs {
            self.set_aux(slot(a), wire(w));
            self.set_aux(slot(b), wire(w));
        }
        for &(w, s) in &flat.halves {
            self.set_aux(slot(s), wire(w));
        }
        let place = |this: &mut Self, p: Place| match p {
            Place::Node(p) => shift(p, addrs),
            Place::Constant(p) => p,
            Place::String(p) => this.realize(book, p),
            Place::Wire { wire: w, .. } => wire(w),
            Place::Caller(_) => unreachable!("a flat plan has no callers"),
        };
        for &(a, b) in &flat.redexes {
            let a = place(self, a);
            let b = place(self, b);
            self.link(a, b);
        }
        let root = place(self, flat.root);
        self.link(root, other);
    }

    fn expand_native(
        &mut self,
        book: &Book,
        native: &NativeDef,
        other: Port,
        addrs: &mut Vec<Addr>,
        cells: &mut Vec<u64>,
        id: u32,
    ) {
        // A fused call binds the root pattern against `other` in place (`bind_call`), which picks
        // the plan for the shape that bound. Only this worker reads the caller's nodes: it popped
        // the redex, so it owns `other`, and the CONs below it are reachable only through its slots.
        let mut callers: Callers = [Port(0); MAX_PATTERN];
        match self.rt.fusion.calls.then(|| bind_call(self, native, other, &mut callers)).flatten() {
            Some(k) => {
                // Step 4 proof: see the single-threaded `Net::expand`'s matching comment.
                let full = (1u32 << native.pattern.len()) - 1;
                let fully_fused = native.shape_of.get(full as usize) == Some(&(k as u16));
                if self.rt.test_generated_fused == Some(id) && fully_fused {
                    crate::generated::fused::gen_fib_fib_n_shape1(self, book, &callers);
                } else if self.rt.test_generated_fib_n == Some(id) && fully_fused {
                    crate::generated::fib_n_fused(self, &callers);
                } else {
                    self.expand_fused(book, native, &native.fused[k], &callers, addrs, cells);
                }
            }
            None => {
                // Step 5 proof: the generated flat function for @fib_n only.
                if self.rt.test_generated_fib_n == Some(id) {
                    crate::generated::flat::gen_fib_fib_n(self, book, other);
                } else {
                    self.expand_flat(book, native, other, addrs, cells);
                }
            }
        }
    }

    // Expand a fused call by walking its shape's plan (`native::FusedPlan`), as the single-threaded
    // `expand_fused` does. A wire with an end in a fused slot is the caller's wire, so it gets no
    // cell: the slot or redex side at its other end takes the caller's argument itself.
    fn expand_fused(
        &mut self,
        book: &Book,
        native: &NativeDef,
        plan: &FusedPlan,
        callers: &Callers,
        addrs: &mut Vec<Addr>,
        cells: &mut Vec<u64>,
    ) {
        addrs.clear();
        // A fused node is never allocated; its placeholder address is never read.
        addrs.resize(native.n_nodes, Addr(u32::MAX));
        for &t in &plan.alloc {
            addrs[t as usize] = self.alloc();
        }
        cells.clear();
        cells.resize(native.wires.count as usize, 0);
        for &w in &plan.cells {
            cells[w as usize] = self.alloc_cell();
        }
        let slot = |i: u32| Slot::new(addrs[i as usize / 2], if i.is_multiple_of(2) { Side::L } else { Side::R });
        let wire = |w: u32| Port::var(Slot(cells[w as usize]));
        let place = |this: &mut Self, p: Place| match p {
            Place::Node(p) => shift(p, addrs),
            Place::Constant(p) => p,
            Place::String(p) => this.realize(book, p),
            Place::Wire { wire: w, .. } => wire(w),
            Place::Caller(c) => this.get_aux(callers[c.node as usize], c.side),
        };
        for &step in &plan.steps {
            match step {
                Step::Leaf(i, p) => {
                    let p = place(self, p);
                    self.set_aux(slot(i), p);
                }
                Step::Pair(w, a, b) => {
                    self.set_aux(slot(a), wire(w));
                    self.set_aux(slot(b), wire(w));
                }
                Step::Half(w, s) => self.set_aux(slot(s), wire(w)),
                Step::Attach(i, c) => {
                    let arg = self.get_aux(callers[c.node as usize], c.side);
                    self.set_aux(slot(i), arg);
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
    }
}

impl Machine for Worker<'_> {
    fn get_aux(&self, node: Port, side: Side) -> Port {
        self.rt.slot(Slot::new(node.addr(), side))
    }

    fn set_aux(&mut self, slot: Slot, p: Port) {
        self.rt.nodes[slot.0 as usize].store(p.0, Relaxed);
    }

    fn alloc(&mut self) -> Addr {
        self.live_nodes += 1;
        if self.free_nodes.is_empty() && self.nodes.0 == self.nodes.1 {
            self.collect_returns();
        }
        if let Some(addr) = self.free_nodes.pop() {
            return addr;
        }
        let mut chunk = self.nodes;
        let node = self.fresh(
            &mut chunk,
            &self.rt.next_node,
            &self.rt.node_owner,
            self.rt.nodes.len() / 2,
            "nodes",
        );
        self.nodes = chunk;
        Addr(node as u32)
    }

    fn fusion(&self) -> Fusion {
        self.rt.fusion
    }

    fn fused(&mut self) -> &mut Fused {
        &mut self.fused
    }

    fn free(&mut self, node: Port) {
        self.live_nodes -= 1;
        let addr = node.addr();
        let owner = self.rt.node_owner[(addr.0 as u64 / self.rt.chunk) as usize].load(Relaxed);
        if owner == self.id {
            self.free_nodes.push(addr);
        } else {
            self.rt.inboxes[owner as usize]
                .lock()
                .unwrap()
                .nodes
                .push(addr);
        }
    }

    fn wire(&mut self, x: Slot, y: Slot) {
        let cell = Port::var(Slot(self.alloc_cell()));
        self.set_aux(x, cell);
        self.set_aux(y, cell);
    }

    fn open(&mut self, slot: Slot) -> Port {
        let p = Port::var(Slot(self.alloc_cell()));
        self.set_aux(slot, p);
        p
    }

    // A VAR names its wire's cell, not a slot, so an end of a wire can move into the new slot as is.
    fn attach(&mut self, slot: Slot, p: Port) {
        self.set_aux(slot, p);
    }

    fn link(&mut self, mut a: Port, mut b: Port) {
        loop {
            if a.tag() != Tag::Var {
                std::mem::swap(&mut a, &mut b);
            }
            if a.tag() != Tag::Var {
                self.redexes.push(a, b); // two principals meet: shrink stack or grow stack
                return;
            }
            // `a` is one end of a wire. Leave `b` in the wire's cell for the other end, unless the
            // other end got there first; then take what it left, and link that with `b` instead.
            b = self.enter(b);
            let cell = a.slot().0;
            let got = Port(self.rt.vars[cell as usize].swap(b.0, AcqRel));
            if got == NONE {
                return;
            }
            self.free_cell(cell);
            a = got;
        }
    }

    // The operand arrived through one or more wires whose other ends were linked already. This end
    // is consumed here instead of being linked, so the cells are freed as they are followed.
    fn take_operand(&mut self, p: Port) -> Port {
        let operand = self.enter(p);
        debug_assert!(
            operand.tag() == Tag::Val,
            "a stage-1 OPE's operand has not arrived"
        );
        operand
    }

    fn follow(&mut self, p: Port) -> Port {
        self.enter(p)
    }

    fn expand(&mut self, book: &Book, r: Port, other: Port) {
        let id = r.payload() as usize;
        let (mut addrs, mut cells) = (
            std::mem::take(&mut self.addrs),
            std::mem::take(&mut self.cells),
        );
        if let Some(native) = book.native.get(id) {
            self.expand_native(book, native, other, &mut addrs, &mut cells, id as u32);
            (self.addrs, self.cells) = (addrs, cells);
            return;
        }
        let (def, wires) = (&book.defs[id], &self.rt.wires[id]);
        addrs.clear();
        addrs.extend(def.nodes.iter().map(|_| self.alloc()));
        cells.clear();
        cells.extend((0..wires.count).map(|_| self.alloc_cell()));
        // A template VAR at slot `t` becomes the cell of t's wire. At the root or a redex side, a VAR
        // names the slot at its other end, which is numbered with the same wire.
        let place = |p: Port, t: u64| {
            if p.tag() == Tag::Var {
                Port::var(Slot(cells[wires.of_slot[t as usize] as usize]))
            } else {
                shift(p, &addrs)
            }
        };
        let top = |p: Port| place(p, if p.tag() == Tag::Var { p.slot().0 } else { 0 });
        for (i, (&addr, &(l, rr))) in addrs.iter().zip(&def.nodes).enumerate() {
            let left = self.realize(book, place(l, 2 * i as u64));
            let right = self.realize(book, place(rr, 2 * i as u64 + 1));
            self.set_aux(Slot::new(addr, Side::L), left);
            self.set_aux(Slot::new(addr, Side::R), right);
        }
        for &(x, y) in &def.redexes {
            let x = self.realize(book, top(x));
            let y = self.realize(book, top(y));
            self.link(x, y);
        }
        let root = self.realize(book, top(def.root));
        self.link(root, other);
        (self.addrs, self.cells) = (addrs, cells);
    }

    // A template string is a literal index. The copy that lands in the heap is a store handle.
    #[inline]
    fn realize(&mut self, book: &Book, p: Port) -> Port {
        if book.literals.is_empty() {
            return p;
        }
        if p.tag() == Tag::Val && p.value().kind == Kind::String {
            let mut shared = self.rt.literals.lock().unwrap();
            let h = intern_literal(&self.rt.store, &mut shared, &book.literals, p.payload());
            Port::val(Value::string(h))
        } else {
            p
        }
    }

    fn copy_val(&mut self, p: Port) {
        if p.tag() == Tag::Val
            && let Some(h) = p.value().as_stored()
        {
            self.rt.store.bump(h);
        }
    }

    fn erase_val(&mut self, p: Port) {
        if p.tag() == Tag::Val
            && let Some(h) = p.value().as_stored()
        {
            self.rt.store.release(h);
        }
    }

    fn write_handle<F: FnOnce(&mut Vec<u32>)>(&mut self, h: Handle, f: F) -> Unique {
        self.rt.store.write(h, f)
    }

    fn handle_alloc(&mut self, data: Vec<u32>) -> Unique {
        self.rt.store.alloc(data)
    }

    fn read_handle<R, F: FnOnce(&[u32]) -> R>(&self, h: Handle, f: F) -> R {
        self.rt.store.read(h, f)
    }

    fn str_alloc(&mut self, data: String) -> Unique {
        self.rt.store.alloc_utf8(data)
    }

    fn read_str<R, F: FnOnce(&str) -> R>(&self, h: Handle, f: F) -> R {
        self.rt.store.read_utf8(h, f)
    }

    fn write_str<F: FnOnce(&mut String)>(&mut self, h: Handle, f: F) -> Unique {
        self.rt.store.write_utf8(h, f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::net::{Book, NoTrace};
    use crate::singlethread::{self, Heap};
    use crate::syntax::{Program, load_str};

    const FIB: &str = include_str!("../programs/fib.ic");

    fn program(src: &str) -> Program {
        load_str(src).unwrap()
    }

    // Run @main on the multithreaded runtime, and read back the result.
    fn run(src: &str, threads: usize) -> String {
        let program = program(src);
        let mut rt = Runtime::new(&program.book, 1 << 19);
        rt.run(program.id("main").unwrap(), threads);
        program.readback(&rt, rt.result())
    }

    // The same, on the single-threaded runtime.
    fn reference(src: &str) -> String {
        let program = program(src);
        let (mut net, out) = singlethread::boot(&program.book, program.id("main").unwrap());
        singlethread::reduce(&mut net, &program.book, &mut NoTrace);
        program.readback(&net, net.heap.get(out))
    }

    const PROGRAMS: [&str; 13] = [
        "@main = out & (a a) ~ (#7 out)",
        "@main = out & #3 ~ $(.LT  #5 out)",
        "@main = out & #-3 ~ $(.AD  #5 out)",
        "@main = (a b) & {a b} ~ (#1 #2)",
        "@main = out & @id ~ (#4u out)\n@id = (x x)",
        // A DUP copies λx.x, and each copy is applied to a different number.
        "@main = (a b) & {f g} ~ (x x) & f ~ (#1 a) & g ~ (#2 b)",
        // Superposition: "3 + _" applied to {#4 #5} gives {#7 #8}.
        "@main = out & {f g} ~ $(.AD  #3 out) & f ~ #4 & g ~ #5",
        // A table of three: #1u picks the middle branch.
        "@main = out & #1u ~ ?[@a @b @c](* out)\n@a = (* #1)\n@b = (* #2)\n@c = (* (* #3))",
        // Both sides discard the second field, so an ERA meets an ERA.
        "@main = out & @f ~ ((#4u *) out)\n@f = ((n *) n)",
        // Dependent REFs: an if/else, a table whose default receives the value, and a strict call.
        // The last branch is the default, so @yes receives `true` too and drops it.
        "@main = out & #true ~ ?[@no @yes](* out)\n@no = (* #20)\n@yes = (* (* #10))",
        "@main = (a b) & #0u ~ ?[@z @one](* a) & #7u ~ ?[@z @one](* b)\n@z = (* #100u)\n@one = (n (* n))",
        "@main = out & #5u ~ ?[@add](#2u out)\n@add = (n (m r)) & n ~ $(.AD  m r)",
        // A copy of a copy of λb. 5 + b. The first copy leaves each OPE copy's operand in a wire
        // cell on the multithreaded runtime, and the second copy must still find it there.
        "@main = (x (y z)) & @add ~ (#5u f) & f ~ {f0 f1} & f0 ~ {2 g0 g1} & g0 ~ (#1u x) \
         & g1 ~ (#2u y) & f1 ~ (#3u z)\n@add = (a (b r)) & a ~ $(.AD  b r)",
    ];

    // Fused calls (runtime-notes §5, "Fused calls"): each binds a definition's root pattern against
    // the caller's CON tree in a different way.
    const FUSED: [&str; 15] = [
        // A direct call: both arguments and the result bind in place.
        "@main = out & @add ~ (#3u (#4u out))\n@add = (a (b r)) & a ~ $(.AD  b r)",
        // A root that is a wire between its own ports: both ends bound, so the two caller ports meet.
        "@main = out & @id ~ (#7u out)\n@id = (x x)",
        // The caller's tuple is wired to itself: its two arguments are one wire.
        "@main = out & @swap ~ (p (p out))\n@swap = (a (b (a b)))",
        // A DUP, an eraser and a returned pair in the pattern's slots.
        "@main = (x y) & @both ~ (#5u (#9u (x y)))\n@both = ({a b} (* (a b)))",
        // Partial application: the rest of the call arrives through a wire, so only the first level
        // fuses, and the rest is an ordinary annihilation on both runtimes.
        "@main = out & @add ~ (#3u f) & f ~ (#4u out)\n@add = (a (b r)) & a ~ $(.AD  b r)",
        // A partly applied call is copied by a DUP and one copy is erased.
        "@main = out & @add ~ (#1u f) & f ~ {g h} & g ~ (#2u out) & h ~ *\n\
         @add = (a (b r)) & a ~ $(.AD  b r)",
        // A nested tuple parameter, as a table arm's environment is.
        "@main = out & @f ~ ((#4u #5u) out)\n@f = ((a b) r) & a ~ $(.AD  b r)",
        // An exact table hands its environment tuple to an arm.
        "@main = out & #1u ~ ?=[@n @y]((#4u #5u) out)\n@n = ((a *) a)\n@y = ((a b) r) & a ~ $(.AD  b r)",
        // A returned pair, destructured by the caller.
        "@main = (x y) & @mk ~ (#1u p) & p ~ (x y)\n@mk = ({a b} (a b))",
        // Fused DUP trees: a value meets a tree of DUPs its template built.
        "@main = (a (b c)) & #5u ~ {a {b c}}",
        // A parameter used three times: a call and a DUP tree fuse.
        "@main = out & @f ~ (#2u out)\n@f = ({x {y z}} r) & x ~ $(.AD  y s) & s ~ $(.AD  z r)",
        // Fused copies: a DUP meets a static CON tree.
        "@main = (a b) & {a b} ~ (#1u (#2u #3u))",
        // REF leaves in the copied tree are copied as pointers, by separate interactions.
        "@main = (a b) & {a b} ~ (@k (#2u @k))\n@k = #9u",
        // A DUP tree meets a CON tree.
        "@main = (a (b c)) & {a {b c}} ~ (#1u (#2u #3u))",
        // Strings are handles: each copy bumps the count, so nothing leaks or is freed early.
        "@main = (a (b c)) & {a {b c}} ~ (\"hi\" (#2u \"yo\"))",
    ];

    #[test]
    fn fused_calls_compute_the_same() {
        let want = [
            "#7u",
            "#7u",
            "(a a)",
            "(#5u #5u)",
            "#7u",
            "#3u",
            "#9u",
            "#9u",
            "(#1u #1u)",
            "(#5u (#5u #5u))",
            "#6u",
            "((#1u (#2u #3u)) (#1u (#2u #3u)))",
            "((@k (#2u @k)) (@k (#2u @k)))",
            "((#1u (#2u #3u)) ((#1u (#2u #3u)) (#1u (#2u #3u))))",
            "((\"hi\" (#2u \"yo\")) ((\"hi\" (#2u \"yo\")) (\"hi\" (#2u \"yo\"))))",
        ];
        for (src, want) in FUSED.iter().zip(want) {
            assert_eq!(reference(src), want, "{src}");
            for threads in [1, 2, 4] {
                assert_eq!(run(src, threads), want, "{src} on {threads} threads");
            }
        }
    }

    // Fusion changes only the work done: with each fusion on or off, both runtimes give the same
    // result, the same live nodes and the same live store objects, on every thread count, and every
    // interaction a fusion saved is one it did in place: count with fusion + fused = count without.
    #[test]
    fn fusion_changes_nothing_but_work() {
        let fib = FIB.replace("#10u", "#12u");
        let tree = TREE.replace("#14u", "#4u");
        let sources = FUSED.iter().chain(&PROGRAMS).copied().chain([fib.as_str(), tree.as_str()]);
        for src in sources {
            let program = program(src);
            let main = program.id("main").unwrap();
            // (result, interactions + fused, live nodes, live store objects)
            let mut first: Option<(String, u64, usize, usize)> = None;
            let one = |f: fn(&mut Fusion)| {
                let mut fusion = Fusion::NONE;
                f(&mut fusion);
                fusion
            };
            let modes = [
                Fusion::ALL,
                Fusion::NONE,
                one(|f| f.calls = true),
                one(|f| f.dup_trees = true),
                one(|f| f.copies = true),
            ];
            for fusion in modes {
                let (mut net, out) = singlethread::boot(&program.book, main);
                net.fusion = fusion;
                let mut count = Count(0);
                singlethread::reduce(&mut net, &program.book, &mut count);
                assert!(fusion != Fusion::NONE || net.fused.total() == 0, "{src}");
                let single = (
                    program.readback(&net, net.heap.get(out)),
                    count.0 + net.fused.total(),
                    net.heap.live(),
                    net.store.live(),
                );
                for threads in [1, 2, 4] {
                    let mut rt = Runtime::new(&program.book, 1 << 16);
                    rt.fusion = fusion;
                    let n = rt.run(main, threads);
                    let at = format!("{src} on {threads} threads, {fusion:?}");
                    assert_eq!(program.readback(&rt, rt.result()), single.0, "{at}");
                    // Both runtimes fuse exactly the same work, so they agree on every number.
                    assert_eq!(n + rt.fused().total(), single.1, "{at}");
                    assert_eq!(rt.fused(), net.fused, "{at}");
                    assert_eq!(rt.store.live(), single.3, "{at}");
                    // The single-threaded heap also holds the probe node.
                    assert_eq!(rt.live_nodes() + 1, single.2 as i64, "{at}");
                    if single.2 == 1 {
                        assert_eq!(rt.live_cells(), 1, "{at}");
                    }
                }
                match &first {
                    None => first = Some(single),
                    Some(fused) => assert_eq!(fused, &single, "fusion changed {src}"),
                }
            }
        }
    }

    #[test]
    fn dependent_refs() {
        assert_eq!(reference(PROGRAMS[7]), "#2");
        assert_eq!(reference(PROGRAMS[9]), "#10");
        assert_eq!(reference(PROGRAMS[10]), "(#100u #7u)");
        assert_eq!(reference(PROGRAMS[11]), "#7u");
    }

    #[test]
    fn copies_of_copies_of_an_operation() {
        let src = PROGRAMS[12];
        assert_eq!(reference(src), "(#6u (#7u #8u))");
        for threads in [1, 2, 4] {
            assert_eq!(run(src, threads), "(#6u (#7u #8u))", "on {threads} threads");
        }
    }

    // ERA-ERA used to flip to itself forever and overflow the stack.
    #[test]
    fn era_meets_era() {
        let src = PROGRAMS[8];
        assert_eq!(reference(src), "#4u");
        for threads in [1, 4] {
            assert_eq!(run(src, threads), "#4u", "on {threads} threads");
        }
    }

    #[test]
    fn utf8_strings_count_scalars() {
        // é is two UTF-8 bytes and one scalar. e + combining acute is two scalars.
        let one = "@main = n\n\"é\" ~ $(.LN #0u n)";
        assert_eq!(reference(one), "#1u");
        assert_eq!(run(one, 2), "#1u");
        let two = "@main = n\n\"e\\u{301}\" ~ $(.LN #0u n)";
        assert_eq!(reference(two), "#2u");
        let cat = "@main = s\n\"a\" ~ $(.UC \"b\" s)";
        assert_eq!(reference(cat), "\"ab\"");
        assert_eq!(run(cat, 2), "\"ab\"");
        let get = "@main = c\n\"é\" ~ $(.GT #0u c)";
        assert_eq!(reference(get), "#233u");
    }

    #[test]
    fn agrees_with_single_threaded_runtime() {
        for src in PROGRAMS {
            for threads in [1, 2, 4] {
                assert_eq!(
                    run(src, threads),
                    reference(src),
                    "{src} on {threads} threads"
                );
            }
        }
    }

    // IPS corpus (runtime-notes §7): ST and MT must agree on result and interaction count (A1).
    #[test]
    fn corpus_counts_agree() {
        let fib20 = FIB.replace("#10u", "#20u");
        let corpus: [(&str, &str); 6] = [
            ("fib20", fib20.as_str()),
            ("bep", include_str!("../programs/bep.ic")),
            ("bs", include_str!("../programs/bs.ic")),
            ("sieve1k", include_str!("../programs/sieve.ic")),
            ("msort1k", include_str!("../programs/msort.ic")),
            ("ab4", include_str!("../programs/alphabeta.ic")),
        ];
        for (name, src) in corpus {
            let program = program(src);
            let main = program.id("main").unwrap();
            let (mut net, out) = singlethread::boot(&program.book, main);
            let mut count = Count(0);
            singlethread::reduce(&mut net, &program.book, &mut count);
            let st_res = program.readback(&net, net.heap.get(out));
            let st_n = count.0;
            for threads in [1usize, 2, 4] {
                let mut rt = Runtime::new(&program.book, 1 << 20);
                let n = rt.run(main, threads);
                let res = program.readback(&rt, rt.result());
                assert_eq!(res, st_res, "{name} on {threads} threads: result");
                assert_eq!(n, st_n, "{name} on {threads} threads: interactions (A1)");
            }
        }
    }

    #[test]
    fn fib() {
        for (n, f) in [(0, 0), (1, 1), (2, 1), (10, 55), (20, 6765)] {
            let src = FIB.replace("#10u", &format!("#{n}u"));
            assert_eq!(reference(&src), format!("#{f}u"), "fib({n})");
            for threads in [1, 2, 8] {
                assert_eq!(
                    run(&src, threads),
                    format!("#{f}u"),
                    "fib({n}) on {threads} threads"
                );
            }
        }
    }

    // Races show up rarely, so run a parallel program many times.
    #[test]
    fn repeated_runs_agree() {
        let src = FIB.replace("#10u", "#16u");
        for _ in 0..50 {
            assert_eq!(run(&src, 8), "#987u");
        }
    }

    #[test]
    fn counts_the_same_interactions_as_single_threaded() {
        let program = program(&FIB.replace("#10u", "#15u"));
        let main = program.id("main").unwrap();
        let mut count = Count(0);
        let (mut net, _) = singlethread::boot(&program.book, main);
        singlethread::reduce(&mut net, &program.book, &mut count);
        for threads in [1, 4] {
            let mut rt = Runtime::new(&program.book, 1 << 19);
            assert_eq!(rt.run(main, threads), count.0);
        }
    }

    struct Count(u64);

    impl crate::net::Tracer for Count {
        fn interaction(&mut self, _: Port, _: Port) {
            self.0 += 1;
        }
    }

    // tree(n) builds a complete binary tree of pairs with 2^n leaves, all of it kept in the result.
    const TREE: &str = "
        @main   = out & #14u ~ ?[@tree_0 @tree_n](* out)
        @tree_0 = (* #0)
        @tree_n = (n (* (a b)))
                & n  ~ $(.SB  #1u p)
                & p  ~ {p0 p1}
                & p0 ~ ?[@tree_0 @tree_n](* a)
                & p1 ~ ?[@tree_0 @tree_n](* b)
    ";

    // Every node the result doesn't use has been freed: the single-threaded runtime keeps only its
    // probe node, and the multithreaded one keeps only the root cell. `nodes` is the size of the result.
    #[test]
    fn nothing_leaks() {
        let fib = FIB.replace("#10u", "#15u");
        let tree = TREE.replace("#14u", "#4u");
        let cases: [(&str, usize); 15] = [
            (&fib, 0),
            (&tree, 15), // 2^4 - 1 pairs
            (PROGRAMS[0], 0),
            (PROGRAMS[1], 0),
            (PROGRAMS[2], 0),
            (PROGRAMS[3], 3),
            (PROGRAMS[4], 0),
            (PROGRAMS[5], 1),
            (PROGRAMS[6], 1),
            (PROGRAMS[7], 0),
            (PROGRAMS[8], 0),
            (PROGRAMS[9], 0),
            (PROGRAMS[10], 1),
            (PROGRAMS[11], 0),
            (PROGRAMS[12], 2),
        ];
        for (src, nodes) in cases {
            let program = program(src);
            let main = program.id("main").unwrap();
            let (mut net, _) = singlethread::boot(&program.book, main);
            singlethread::reduce(&mut net, &program.book, &mut NoTrace);
            assert_eq!(net.heap.live(), 1 + nodes, "single-threaded: {src}");
            for threads in [1, 4] {
                let mut rt = Runtime::new(&program.book, 1 << 16);
                rt.run(main, threads);
                assert_eq!(rt.live_nodes(), nodes as i64, "{src} on {threads} threads");
                if nodes == 0 {
                    assert_eq!(rt.live_cells(), 1, "{src} on {threads} threads");
                }
            }
        }
    }

    // fib(20) takes 274,620 interactions but never has much alive at once, so a small heap is enough.
    #[test]
    fn freed_memory_is_reused() {
        let src = FIB.replace("#10u", "#20u");
        let program = program(&src);
        for threads in [1, 4] {
            let mut rt = Runtime::new(&program.book, 1 << 12);
            rt.run(program.id("main").unwrap(), threads);
            assert_eq!(program.readback(&rt, rt.result()), "#6765u");
        }
    }

    #[test]
    #[should_panic(expected = "try a larger --nodes")]
    fn running_out_of_memory_stops_every_worker() {
        let program = program(TREE);
        let mut rt = Runtime::new(&program.book, 1 << 12);
        rt.run(program.id("main").unwrap(), 4);
    }

    // The one redex is ill-typed. The worker that takes it panics, and the other three, waiting
    // for work, must stop rather than wait for it forever.
    #[test]
    #[should_panic(expected = "ill-typed: SWI")]
    fn a_panic_stops_every_worker() {
        let program = program("@main = out & #0 ~ ?[@a @a](* out)\n@a = (* #0u)");
        let mut rt = Runtime::new(&program.book, 1 << 12);
        rt.run(program.id("main").unwrap(), 4);
    }

    // A second `run` used to bump literal handles the first run had already freed, and it left the
    // previous result's objects in the store. The heap cursors also only moved forward, so a program
    // that filled the heap could not run again.
    #[test]
    fn a_second_run_starts_from_an_empty_store() {
        let fib = program(&FIB.replace("#10u", "#20u"));
        let mut rt = Runtime::new(&fib.book, 1 << 12);
        let main = fib.id("main").unwrap();
        rt.run(main, 1);
        assert_eq!(fib.readback(&rt, rt.result()), "#6765u");
        rt.run(main, 1);
        assert_eq!(fib.readback(&rt, rt.result()), "#6765u");
        assert_eq!(rt.store.live(), 0);

        let cat = program("@main = s\n\"a\" ~ $(.UC \"b\" s)");
        let mut rt = Runtime::new(&cat.book, 1 << 12);
        let main = cat.id("main").unwrap();
        rt.run(main, 2);
        assert_eq!(cat.readback(&rt, rt.result()), "\"ab\"");
        assert_eq!(rt.store.live(), 1);
        rt.run(main, 2);
        assert_eq!(cat.readback(&rt, rt.result()), "\"ab\"");
        assert_eq!(rt.store.live(), 1);

        // The literal is erased by `len`, so the map's handle is free before the second run.
        let len = program("@main = n\n\"é\" ~ $(.LN #0u n)");
        let mut rt = Runtime::new(&len.book, 1 << 12);
        let main = len.id("main").unwrap();
        rt.run(main, 2);
        assert_eq!(len.readback(&rt, rt.result()), "#1u");
        assert_eq!(rt.store.live(), 0);
        rt.run(main, 2);
        assert_eq!(len.readback(&rt, rt.result()), "#1u");
        assert_eq!(rt.store.live(), 0);
    }

    #[test]
    fn handle_store_is_shared() {
        // The multithreaded runtime uses the same store hooks as the single-threaded one.
        // Alloc and release through the shared store; interact paths are covered in singlethread.
        let book = Book::default();
        let rt = Runtime::new(&book, 1 << 10);
        let h = Handle::from_index(rt.alloc_handle(vec![7, 8]).payload());
        assert_eq!(rt.store.refs(h), 1);
        rt.store.bump(h);
        assert_eq!(rt.store.refs(h), 2);
        rt.store.release(h);
        rt.store.release(h);
        assert_eq!(rt.store.live(), 0);
    }
}
