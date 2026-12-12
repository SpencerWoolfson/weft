//! `.ic` text format: re-exported from the `net` crate, plus heap [`View`] impls and the load path.
//!
//! [`assemble`] builds a [`Program`] only. Prefer [`load`] / [`load_str`] when reducing: those run
//! prereduce and `compile_natives`.

pub use net::syntax::*;

use crate::multithread::Runtime;
use crate::singlethread::{Heap, Net};
use crate::store::Handle;
use net::{Port, Slot};

impl<H: Heap> View for Net<H> {
    fn get(&self, slot: Slot) -> Port {
        self.heap.get(slot)
    }

    fn wire_key(&self, var: Port, here: Option<Slot>) -> (u64, u64) {
        slot_pair_key(var, here)
    }

    fn utf8(&self, index: u32) -> Option<String> {
        Some(self.store.utf8(Handle::from_index(index)))
    }

    // A copy, which `CLAUDE.md` allows only off the hot path: this is for printing a result.
    fn array(&self, index: u32) -> Option<Vec<u32>> {
        Some(self.store.data(Handle::from_index(index)))
    }
}

impl View for Runtime<'_> {
    fn get(&self, slot: Slot) -> Port {
        self.resolve(self.slot(slot))
    }

    fn wire_key(&self, var: Port, _here: Option<Slot>) -> (u64, u64) {
        (var.slot().0, var.slot().0)
    }

    fn utf8(&self, index: u32) -> Option<String> {
        Some(self.store.utf8(Handle::from_index(index)))
    }

    // A copy, which `CLAUDE.md` allows only off the hot path: this is for printing a result.
    fn array(&self, index: u32) -> Option<Vec<u32>> {
        Some(self.store.data(Handle::from_index(index)))
    }
}

/// Assemble, prereduce, and compile native expanders — the usual path before reducing.
pub fn load(defs: &[Definition]) -> Result<Program, Error> {
    let mut program = assemble(defs)?;
    net::prereduce::prereduce_book(&mut program.book);
    program.book.compile_natives();
    Ok(program)
}

/// Parse source, then [`load`].
pub fn load_str(src: &str) -> Result<Program, Error> {
    load(&parse(src)?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::net::NoTrace;
    use crate::singlethread::{boot, reduce};

    const FIB: &str = include_str!("../programs/fib.ic");

    fn program(src: &str) -> Program {
        load_str(src).unwrap()
    }

    fn run(src: &str) -> String {
        let program = program(src);
        let (mut net, out) = boot(&program.book, program.id("main").unwrap());
        reduce(&mut net, &program.book, &mut NoTrace);
        program.readback(&net, net.heap.get(out))
    }

    // A dependent REF on a table: 0 and 1 have their own branches, and @many is the default.
    const TABLES: &str = "
        @main [a b] =
          #10u ~ ?[@zero @one @many](* a)
          #3u ~ ?[@zero @one @many](* b)
        @zero = (* #0u)
        @one  = (* #1u)
        @many = (n (* n))
    ";

    #[test]
    fn tables_run() {
        assert_eq!(run(TABLES), "(#10u #3u)");
        assert_eq!(
            run(&TABLES.replace("#10u ~", "#0u ~").replace("#3u ~", "#1u ~")),
            "(#0u #1u)"
        );
        // An exact table has no default, so its last branch takes `(x r)` like the others.
        let exact = "
            @main [a b] =
              #true ~ ?=[@no @yes](#7u a)
              #1u ~ ?=[@no @yes](#8u b)
            @no  = (* #0u)
            @yes = (x x)
        ";
        assert_eq!(run(exact), "(#7u #8u)");
    }

    #[test]
    fn fib() {
        for (n, f) in [(0, 0), (1, 1), (2, 1), (10, 55), (20, 6765)] {
            assert_eq!(
                run(&FIB.replace("#10u", &format!("#{n}u"))),
                format!("#{f}u")
            );
        }
    }

    #[test]
    fn small_programs() {
        assert_eq!(run("@main = out & (a a) ~ (#7 out)"), "#7");
        assert_eq!(run("@main = out & #3 ~ $(.LT  #5 out)"), "#true");
        assert_eq!(run("@main = out & #-3 ~ $(.AD  #5 out)"), "#2");
        assert_eq!(run("@main = (a b) & {a b} ~ (#1 #2)"), "((#1 #2) (#1 #2))");
        assert_eq!(run("@main = out & @id ~ (#4u out)\n@id = (x x)"), "#4u");
    }
}
