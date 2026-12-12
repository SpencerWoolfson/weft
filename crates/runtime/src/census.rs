//! Bit census for the node-layout project (proposal questions 1 and 9).
//!
//! Observes every port in a `Book` template (including aux slots) and every principal port that
//! meets in an interaction. Compiles away when a run uses [`NoTrace`] instead: this type is only
//! constructed when census is on.

use std::collections::BTreeSet;
use std::fmt;

use crate::net::{
    Agent, Book, Kind, Port, TableRef, Tracer, comb_children, ctor_tag, label, ope_code, ope_lit, ope_stage,
};

/// Distinct values seen for one decoded field, plus the bitwise OR of raw samples.
#[derive(Default)]
struct Field {
    values: BTreeSet<u32>,
    bits_or: u32,
    samples: u64,
}

impl Field {
    fn observe(&mut self, v: u32) {
        self.values.insert(v);
        self.bits_or |= v;
        self.samples += 1;
    }

    fn cardinality(&self) -> usize {
        self.values.len()
    }

    fn max(&self) -> Option<u32> {
        self.values.iter().next_back().copied()
    }

    /// Bits needed to hold every value seen (0 if empty or only 0).
    fn bits_needed(&self) -> u32 {
        match self.max() {
            None | Some(0) => 0,
            Some(m) => 32 - m.leading_zeros(),
        }
    }

    fn absorb(&mut self, other: &Field) {
        self.values.extend(&other.values);
        self.bits_or |= other.bits_or;
        self.samples += other.samples;
    }
}

/// Per-tag raw `ext` / payload OR and sample count.
#[derive(Default, Clone, Copy)]
struct TagRaw {
    samples: u64,
    ext_or: u32,
    payload_or: u32,
}

/// Aggregate bit / field census over templates and interactions.
#[derive(Default)]
pub struct Census {
    by_tag: [TagRaw; Agent::COUNT],
    // Decoded fields (proposal §6.1 questions 1 and 9).
    levels: Field,
    table_ids: Field,
    def_ids: Field,
    kinds: Field,
    op_codes: Field,
    stages: Field,
    con_children: Field,
    con_roles: Field,
    ctor_tags: Field,
    dup_children: Field,
    ope_lit_true: u64,
    ope_lit_false: u64,
    swi_children: Field,
    era_ext_nonzero: u64,
    era_payload_nonzero: u64,
    // Template slots that held a VAL / REF / ERA (leaf in a node slot).
    slot_leaf_samples: u64,
    interactions: u64,
}

impl Census {
    /// Observe every port in the book's templates (roots, redexes, both aux slots of every node).
    pub fn observe_book(&mut self, book: &Book) {
        for def in &book.defs {
            self.observe_port(def.root);
            for &(a, b) in &def.redexes {
                self.observe_port(a);
                self.observe_port(b);
            }
            for &(l, r) in &def.nodes {
                self.observe_slot(l);
                self.observe_slot(r);
            }
        }
    }

    fn observe_slot(&mut self, p: Port) {
        if matches!(p.agent(), Agent::Val | Agent::Ref | Agent::Era) {
            self.slot_leaf_samples += 1;
        }
        self.observe_port(p);
    }

    pub fn observe_port(&mut self, p: Port) {
        let tag = p.agent();
        let raw = &mut self.by_tag[tag as usize];
        raw.samples += 1;
        raw.ext_or |= p.ext();
        raw.payload_or |= p.payload();

        match tag {
            Agent::Var => {}
            Agent::Ref => {
                self.def_ids.observe(p.payload());
            }
            Agent::Era => {
                if p.ext() != 0 {
                    self.era_ext_nonzero += 1;
                }
                if p.payload() != 0 {
                    self.era_payload_nonzero += 1;
                }
            }
            Agent::Val => {
                self.kinds.observe(p.ext());
            }
            Agent::Con => {
                self.con_children.observe(comb_children(p.ext()));
                self.con_roles.observe(label(p.ext()));
            }
            Agent::Ctor => {
                self.ctor_tags.observe(ctor_tag(label(p.ext())));
            }
            Agent::Dup => {
                self.levels.observe(label(p.ext()));
                self.dup_children.observe(comb_children(p.ext()));
            }
            Agent::Ope => {
                self.op_codes.observe(ope_code(p.ext()));
                self.stages.observe(ope_stage(p.ext()));
                if ope_lit(p.ext()) {
                    self.ope_lit_true += 1;
                } else {
                    self.ope_lit_false += 1;
                }
            }
            Agent::Swi => {
                let t = TableRef::from_ext(p.ext());
                self.table_ids.observe(t.table);
                self.swi_children.observe(t.children);
            }
        }
    }

    pub fn interactions(&self) -> u64 {
        self.interactions
    }

    /// Fold another census into this one (OR raw bits, union field sets, add counts).
    pub fn absorb(&mut self, other: &Census) {
        for i in 0..8 {
            self.by_tag[i].samples += other.by_tag[i].samples;
            self.by_tag[i].ext_or |= other.by_tag[i].ext_or;
            self.by_tag[i].payload_or |= other.by_tag[i].payload_or;
        }
        self.levels.absorb(&other.levels);
        self.table_ids.absorb(&other.table_ids);
        self.def_ids.absorb(&other.def_ids);
        self.kinds.absorb(&other.kinds);
        self.op_codes.absorb(&other.op_codes);
        self.stages.absorb(&other.stages);
        self.con_children.absorb(&other.con_children);
        self.con_roles.absorb(&other.con_roles);
        self.ctor_tags.absorb(&other.ctor_tags);
        self.dup_children.absorb(&other.dup_children);
        self.ope_lit_true += other.ope_lit_true;
        self.ope_lit_false += other.ope_lit_false;
        self.swi_children.absorb(&other.swi_children);
        self.era_ext_nonzero += other.era_ext_nonzero;
        self.era_payload_nonzero += other.era_payload_nonzero;
        self.slot_leaf_samples += other.slot_leaf_samples;
        self.interactions += other.interactions;
    }

    /// Bits of free `ext` never set for this tag (of the 29), ignoring tag-specific reserved uses.
    fn unused_ext_bits(tag: Agent, ext_or: u32) -> Vec<u32> {
        let used = match tag {
            // VAR does not use the ext/payload split.
            Agent::Var => return Vec::new(),
            Agent::Ref => ext_or, // ext unused since level offsets were dropped
            Agent::Era => ext_or,
            Agent::Val => ext_or, // Kind in low bits in practice
            Agent::Con => ext_or,
            Agent::Dup => ext_or,
            Agent::Ope => ext_or,
            Agent::Ctor => ext_or,
            Agent::Swi => ext_or, // fully packed today
        };
        (0..29).filter(|&i| used & (1 << i) == 0).collect()
    }
}

impl Tracer for Census {
    fn interaction(&mut self, a: Port, b: Port) {
        self.interactions += 1;
        self.observe_port(a);
        self.observe_port(b);
    }
}

impl fmt::Display for Census {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        writeln!(f, "interactions {:>12}", self.interactions)?;
        writeln!(f, "slot leaves  {:>12}  (VAL/REF/ERA in template aux slots)", self.slot_leaf_samples)?;
        writeln!(f)?;
        writeln!(f, "Per-tag raw bits (OR of every sample; free = never set in 0..28)")?;
        writeln!(f, "{:<6}{:>12}{:>12}{:>12}  unused ext bits", "tag", "samples", "ext_or", "payload_or")?;
        for tag in [
            Agent::Var,
            Agent::Ref,
            Agent::Era,
            Agent::Val,
            Agent::Con,
            Agent::Dup,
            Agent::Ope,
            Agent::Swi,
            Agent::Ctor,
        ] {
            let raw = self.by_tag[tag as usize];
            if raw.samples == 0 {
                continue;
            }
            let unused = Self::unused_ext_bits(tag, raw.ext_or);
            let unused_s = if unused.is_empty() {
                "none".to_string()
            } else if unused.len() > 12 {
                format!("{}..{} ({} bits)", unused[0], unused[unused.len() - 1], unused.len())
            } else {
                format!("{unused:?}")
            };
            writeln!(
                f,
                "{:<6}{:>12}{:>12}{:>12}  {unused_s}",
                format!("{tag:?}"),
                raw.samples,
                format!("0x{:x}", raw.ext_or),
                format!("0x{:x}", raw.payload_or),
            )?;
        }
        writeln!(f)?;
        writeln!(f, "Decoded fields (cardinality / max / bits needed / samples)")?;
        for (name, field) in [
            ("DUP levels", &self.levels),
            ("DUP children", &self.dup_children),
            ("CON children", &self.con_children),
            ("CON roles", &self.con_roles),
            ("CTOR tags", &self.ctor_tags),
            ("VAL kinds", &self.kinds),
            ("OPE codes", &self.op_codes),
            ("OPE stages", &self.stages),
            ("SWI table ids", &self.table_ids),
            ("SWI children", &self.swi_children),
            ("REF def ids", &self.def_ids),
        ] {
            if field.samples == 0 {
                continue;
            }
            writeln!(
                f,
                "  {name:<14}  card {:>4}  max {:>8}  bits {:>2}  samples {:>12}  or 0x{:x}",
                field.cardinality(),
                field.max().unwrap_or(0),
                field.bits_needed(),
                field.samples,
                field.bits_or,
            )?;
        }
        writeln!(
            f,
            "  OPE lit          true {:>8}  false {:>8}",
            self.ope_lit_true, self.ope_lit_false
        )?;
        writeln!(
            f,
            "  ERA nonzero      ext {:>8}  payload {:>8}",
            self.era_ext_nonzero, self.era_payload_nonzero
        )?;
        if !self.kinds.values.is_empty() {
            write!(f, "  kinds seen:")?;
            for k in &self.kinds.values {
                write!(f, " {:?}", Kind::from_code(*k))?;
            }
            writeln!(f)?;
        }
        if !self.levels.values.is_empty() {
            write!(f, "  levels seen:")?;
            for l in &self.levels.values {
                write!(f, " {l}")?;
            }
            writeln!(f)?;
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
    fn census_sees_annihilate_and_unused_era_ext() {
        let program = load_str("@main = out & (a a) ~ (#7 out)").unwrap();
        let (mut net, _) = boot(&program.book, program.id("main").unwrap());
        let mut c = Census::default();
        c.observe_book(&program.book);
        reduce(&mut net, &program.book, &mut c);
        assert_eq!(c.interactions, 1);
        assert!(c.by_tag[Agent::Con as usize].samples >= 1);
        assert!(c.by_tag[Agent::Val as usize].samples >= 1);
        // ERA unused in this program.
        assert_eq!(c.by_tag[Agent::Era as usize].samples, 0);
        assert_eq!(c.era_ext_nonzero, 0);
    }

    #[test]
    fn no_trace_path_unchanged() {
        // Smoke: Census is opt-in; NoTrace still compiles the reduce path.
        use crate::singlethread::Heap;
        let program = load_str("@main = out & (a a) ~ (#7 out)").unwrap();
        let (mut net, out) = boot(&program.book, program.id("main").unwrap());
        reduce(&mut net, &program.book, &mut crate::net::NoTrace);
        assert_eq!(net.heap.get(out).agent(), Agent::Val);
        assert_eq!(net.heap.get(out).value().bits, 7);
    }
}
