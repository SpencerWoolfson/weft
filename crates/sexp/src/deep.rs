//! Grows the stack on the heap for deep recursive walks.

/// Runs `f` with room for one more level of a recursive pass. Each pass recurses once per nested
/// expression, so a program nested hundreds deep would overflow a thread's stack. `stacker` checks
/// how much stack is left, and when less than RED_ZONE remains, it runs `f` on a new STACK_SIZE
/// segment allocated on the heap.
pub fn deep<R>(f: impl FnOnce() -> R) -> R {
    const RED_ZONE: usize = 64 * 1024;
    const STACK_SIZE: usize = 1024 * 1024;
    stacker::maybe_grow(RED_ZONE, STACK_SIZE, f)
}

/// Runs `f` on a fresh stack of `WHOLE_STACK` bytes. `deep` guards the passes written by hand, but
/// it can't reach the code Rust generates for `#[derive(Clone)]` or for freeing a tree, which
/// recurse once per level too. A 1,024-element `sort` nests tens of thousands of levels deep
/// (`work/pipeline-audit.md` §3.1), more than a thread's stack holds. So a driver that compiles a
/// program runs the whole pipeline, freeing included, inside this.
///
/// The memory is reserved, not used: the operating system hands out pages only as the stack
/// reaches them, so a small program costs no more than before.
pub fn with_stack<R>(f: impl FnOnce() -> R) -> R {
    const WHOLE_STACK: usize = 1 << 30; // 1 GiB of address space
    stacker::grow(WHOLE_STACK, f)
}
