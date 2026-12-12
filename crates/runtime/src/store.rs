//! Reference-counted heap for handle VALs.
//!
//! Immediate VALs (`I32`, `Bool`, `U32`) carry their bits in the port. A handle VAL's payload is a
//! [`Handle`]: an opaque index into this store. `DUP` bumps the count; `ERA` drops it and frees
//! the slot at zero.
//!
//! **Layout.** Refcounts live in their own array; `0` means the slot is free. That is the source of
//! truth for liveness. A free list caches those zeros so alloc stays O(1) — scanning for a zero on
//! every alloc would be safe but slow. Data sits in a parallel array.
//!
//! **Invariant.** The refcount is never zero while a reference is still out there. Holding a
//! [`Handle`] means that object's count is at least 1. Only `alloc`, `bump`, and `write` mint
//! handles; only `release` retires them.
//!
//! **Lazy copying (CoW).** Reads only look at the data. [`Store::write`] returns a [`Unique`]: if
//! the count was 1, the same address; otherwise a fresh copy. See runtime-notes §9, "Handles for
//! large data".
//!
//! **One mutex for every worker.** All array/string ops take `inner`. Under MT, hot `get`/`set`
//! serialize here (gap-closing D2). Optional wait timing (`set_time_locks`) feeds `--profile`.
//!
//! Close to type-safe: the index is private, and the store API talks only in [`Handle`] /
//! [`Unique`]. Decoding a payload from a `Kind::Handle` VAL is the remaining trust boundary
//! (`Handle::from_index`).

use std::sync::Mutex;
use std::sync::MutexGuard;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering::*};
use std::time::Instant;

// Handle / Unique live in the `net` crate (VAL payloads). Re-export for the store API.
pub use net::{Handle, Unique};

// An array is a flat list of words. A string is Rust's `String`: always valid UTF-8.
pub enum Object {
    Words(Vec<u32>),
    Utf8(String),
}

// `refs[i] == 0` iff slot i is free. `free` is a cache of those zeros for O(1) alloc.
#[derive(Default)]
struct Inner {
    refs: Vec<AtomicU32>,
    data: Vec<Object>,
    free: Vec<u32>,
}

// Shared by every worker.
#[derive(Default)]
pub struct Store {
    inner: Mutex<Inner>,
    /// When true, each lock acquisition adds wait time to [`Self::lock_wait_ns`].
    time_locks: AtomicBool,
    lock_wait_ns: AtomicU64,
    lock_acquires: AtomicU64,
}

impl Store {
    /// Turn lock-wait accounting on or off (used by `--profile`). Off by default so ST IPS stays clean.
    pub fn set_time_locks(&self, on: bool) {
        self.time_locks.store(on, Relaxed);
        if on {
            self.lock_wait_ns.store(0, Relaxed);
            self.lock_acquires.store(0, Relaxed);
        }
    }

    /// Nanoseconds spent blocked in `Mutex::lock` since the last [`Self::set_time_locks`]`(true)`.
    pub fn lock_wait_ns(&self) -> u64 {
        self.lock_wait_ns.load(Relaxed)
    }

    /// How many times the store mutex was taken since timing was enabled.
    pub fn lock_acquires(&self) -> u64 {
        self.lock_acquires.load(Relaxed)
    }

    fn lock(&self) -> MutexGuard<'_, Inner> {
        self.lock_acquires.fetch_add(1, Relaxed);
        if self.time_locks.load(Relaxed) {
            let t = Instant::now();
            let g = self.inner.lock().unwrap();
            self.lock_wait_ns
                .fetch_add(t.elapsed().as_nanos() as u64, Relaxed);
            g
        } else {
            self.inner.lock().unwrap()
        }
    }

    // Allocate an object with one reference. The result is unique.
    pub fn alloc(&self, data: Vec<u32>) -> Unique {
        let mut g = self.lock();
        let id = if let Some(id) = g.free.pop() {
            debug_assert_eq!(
                g.refs[id as usize].load(Relaxed),
                0,
                "free list entry was not zero"
            );
            g.refs[id as usize].store(1, Relaxed);
            g.data[id as usize] = Object::Words(data);
            id
        } else {
            let id = g.refs.len() as u32;
            g.refs.push(AtomicU32::new(1));
            g.data.push(Object::Words(data));
            id
        };
        Unique::new(Handle::from_index(id))
    }

    // Allocate a UTF-8 string with one reference. The result is unique.
    pub fn alloc_utf8(&self, data: String) -> Unique {
        let mut g = self.lock();
        let id = if let Some(id) = g.free.pop() {
            debug_assert_eq!(
                g.refs[id as usize].load(Relaxed),
                0,
                "free list entry was not zero"
            );
            g.refs[id as usize].store(1, Relaxed);
            g.data[id as usize] = Object::Utf8(data);
            id
        } else {
            let id = g.refs.len() as u32;
            g.refs.push(AtomicU32::new(1));
            g.data.push(Object::Utf8(data));
            id
        };
        Unique::new(Handle::from_index(id))
    }

    // A new VAL port will hold this handle (DUP, or an eager copy in commute). Count stays ≥ 1.
    pub fn bump(&self, h: Handle) {
        let g = self.lock();
        let n = g.refs[h.index() as usize].fetch_add(1, Relaxed);
        assert!(n > 0, "bump of free handle {}", h.index());
    }

    // A VAL port holding this handle was erased or consumed. At zero the slot is free again:
    // clear its data and push the index onto the free list.
    pub fn release(&self, h: Handle) {
        let mut g = self.lock();
        let prev = g.refs[h.index() as usize].fetch_sub(1, Release);
        assert!(prev > 0, "release of free handle {}", h.index());
        if prev == 1 {
            g.data[h.index() as usize] = Object::Words(Vec::new());
            g.free.push(h.index());
        }
    }

    pub fn refs(&self, h: Handle) -> u32 {
        let g = self.lock();
        let n = g.refs[h.index() as usize].load(Relaxed);
        assert!(n > 0, "refs of free handle {}", h.index());
        n
    }

    // How many objects are allocated and not yet freed.
    pub fn live(&self) -> usize {
        let g = self.lock();
        g.refs.len() - g.free.len()
    }

    // Run f on the object's words, borrowed, and return what it returns. No refcount change: reads
    // need nothing for lazy copying. The store stays locked while f runs, so f must not use the
    // store; it should only look at the words.
    pub fn read<R>(&self, h: Handle, f: impl FnOnce(&[u32]) -> R) -> R {
        let g = self.lock();
        assert!(
            g.refs[h.index() as usize].load(Relaxed) > 0,
            "data of free handle {}",
            h.index()
        );
        match &g.data[h.index() as usize] {
            Object::Words(words) => f(words),
            Object::Utf8(_) => panic!("array read of a string handle {}", h.index()),
        }
    }

    // As `read`, on a string.
    pub fn read_utf8<R>(&self, h: Handle, f: impl FnOnce(&str) -> R) -> R {
        let g = self.lock();
        assert!(
            g.refs[h.index() as usize].load(Relaxed) > 0,
            "utf8 of free handle {}",
            h.index()
        );
        match &g.data[h.index() as usize] {
            Object::Utf8(text) => f(text),
            Object::Words(_) => panic!("string read of an array handle {}", h.index()),
        }
    }

    // A copy of the object's words. O(size): use `read` to look at a few of them.
    pub fn data(&self, h: Handle) -> Vec<u32> {
        self.read(h, <[u32]>::to_vec)
    }

    // A copy of the string. O(size): use `read_utf8` to look at part of it.
    pub fn utf8(&self, h: Handle) -> String {
        self.read_utf8(h, str::to_owned)
    }

    // Lazy-copy write. Always returns a [`Unique`]: the same address when the count is 1, otherwise
    // a fresh copy. Consumes the caller's reference to `h` when a copy is made.
    pub fn write(&self, h: Handle, f: impl FnOnce(&mut Vec<u32>)) -> Unique {
        let id = if self.refs(h) == 1 {
            h
        } else {
            let data = self.data(h);
            self.release(h);
            self.alloc(data).handle()
        };
        let mut g = self.lock();
        debug_assert_eq!(g.refs[id.index() as usize].load(Relaxed), 1);
        match &mut g.data[id.index() as usize] {
            Object::Words(words) => f(words),
            Object::Utf8(_) => panic!("array write of a string handle {}", id.index()),
        }
        Unique::new(id)
    }

    pub fn write_utf8(&self, h: Handle, f: impl FnOnce(&mut String)) -> Unique {
        let id = if self.refs(h) == 1 {
            h
        } else {
            let data = self.utf8(h);
            self.release(h);
            self.alloc_utf8(data).handle()
        };
        let mut g = self.lock();
        debug_assert_eq!(g.refs[id.index() as usize].load(Relaxed), 1);
        match &mut g.data[id.index() as usize] {
            Object::Utf8(text) => f(text),
            Object::Words(_) => panic!("string write of an array handle {}", id.index()),
        }
        Unique::new(id)
    }

    // Rebuild the free list by scanning for zero refcounts. Debug / recovery only; alloc uses the
    // free list, not a scan, so it stays fast.
    #[cfg(test)]
    fn free_by_scanning_zeros(&self) -> Vec<u32> {
        let g = self.lock();
        g.refs
            .iter()
            .enumerate()
            .filter(|(_, r)| r.load(Relaxed) == 0)
            .map(|(i, _)| i as u32)
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn write_returns_same_address_when_unique() {
        let store = Store::default();
        let u = store.alloc(vec![1, 2]);
        let h = u.handle();
        let out = store.write(h, |d| d[0] = 9);
        assert_eq!(out.handle(), h);
        assert_eq!(store.data(h), vec![9, 2]);
        assert_eq!(store.live(), 1);
        store.release(h);
    }

    #[test]
    fn write_copies_when_shared() {
        let store = Store::default();
        let h = store.alloc(vec![1, 2]).handle();
        store.bump(h);
        assert_eq!(store.refs(h), 2);

        let fresh = store.write(h, |d| d[0] = 9);
        assert_ne!(fresh.handle(), h);
        assert_eq!(store.refs(h), 1); // the other sharer still holds h
        assert_eq!(store.refs(fresh.handle()), 1);
        assert_eq!(store.data(fresh.handle()), vec![9, 2]);
        assert_eq!(store.data(h), vec![1, 2]); // shared original unchanged
        assert_eq!(store.live(), 2);

        store.release(h);
        store.release(fresh.handle());
        assert_eq!(store.live(), 0);
    }

    #[test]
    fn zero_means_free_and_free_list_matches_scan() {
        let store = Store::default();
        let a = store.alloc(vec![1]).handle();
        let b = store.alloc(vec![2]).handle();
        store.release(a);
        assert_eq!(store.live(), 1);
        let zeros = store.free_by_scanning_zeros();
        assert_eq!(zeros, vec![a.index()]);
        // Reuse the free slot; still one live object (b), then a new one in a's old index.
        let c = store.alloc(vec![3]).handle();
        assert_eq!(c.index(), a.index());
        assert_eq!(store.live(), 2);
        store.release(b);
        store.release(c);
        assert_eq!(store.live(), 0);
        assert_eq!(store.free_by_scanning_zeros().len(), 2);
    }

    #[test]
    fn time_locks_counts_acquires() {
        let store = Store::default();
        store.set_time_locks(true);
        let h = store.alloc(vec![1]).handle();
        let _ = store.refs(h);
        store.release(h);
        assert!(store.lock_acquires() >= 3);
        assert!(store.lock_wait_ns() < 1_000_000_000); // sanity: under a second on an idle mutex
    }
}
