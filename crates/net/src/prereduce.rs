//! Compile-time shrinking of definition templates (runtime-notes §6 Compiling #2, §8, §11.17).
//!
//! Only `ERA ~ ERA` redexes are dropped for now. Other EraseLeaf pairs (`VAL`/`REF` ~ `ERA`) still
//! need the leaf erased or the ports compacted; dropping them alone leaves a broken template.
//! Annihilation, `DUP` copy and known `OPE` need open-wire surgery and node compaction next.
//! Expansion and commutation stay out, so the pass always stops.
//!
//! This is a compiler-phase net-IR pass. Call it after [`crate::syntax::assemble`] and before
//! printing or reducing. The runtime load path also calls it for hand-written `.ic`.

use crate::{Book, Def, Tag};

/// Shrink every definition in `book` in place.
pub fn prereduce_book(book: &mut Book) {
    for def in &mut book.defs {
        prereduce_def(def);
    }
}

/// Shrink one definition template in place. Safe to call more than once.
pub fn prereduce_def(def: &mut Def) {
    def.redexes
        .retain(|&(a, b)| !(a.tag() == Tag::Era && b.tag() == Tag::Era));
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Port, Value};
    use crate::syntax::{assemble, parse};

    #[test]
    fn drops_era_era_only() {
        let mut def = Def {
            nodes: vec![],
            redexes: vec![
                (Port::val(Value::u32(1)), Port::new(Tag::Era, 0, 0)),
                (Port::new(Tag::Era, 0, 0), Port::new(Tag::Era, 0, 0)),
            ],
            root: Port::val(Value::u32(0)),
        };
        prereduce_def(&mut def);
        assert_eq!(def.redexes.len(), 1);
        assert_eq!(def.redexes[0].0.tag(), Tag::Val);
    }

    #[test]
    fn leaves_ordinary_redexes_alone() {
        let mut program = assemble(&parse("@main = out & (a a) ~ (#7 out)").unwrap()).unwrap();
        let before = program.book.defs[0].redexes.clone();
        prereduce_book(&mut program.book);
        assert_eq!(program.book.defs[0].redexes, before);
    }
}
