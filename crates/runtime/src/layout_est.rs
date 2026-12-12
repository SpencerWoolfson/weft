//! Static (template-only) estimates for node-layout Phase 2 prep.
//!
//! Walks a [`Book`] without reducing. Does not change interaction rules.
//! Used to propose numbered-CON / OPE-imm savings under the runtime-optimization pause.

use std::fmt;

use crate::net::{Agent, Book, Kind, Port, Tag, ope_lit, ope_stage};

/// Counts that support Phase 2 prototype proposals (paper estimates only).
#[derive(Default, Clone, Debug)]
pub struct LayoutEst {
    /// Template nodes (sum over defs).
    pub nodes: u64,
    /// Nodes whose principal agent would be CON (count of CON ports stored as node slots…):
    /// actually: each template node is a pair of aux ports; we count nodes whose *identity*
    /// we infer from how they appear. Simpler: count template slots that are CON principals
    /// by scanning: a node index appears as CON payload. Easier approach below.
    pub con_nodes: u64,
    /// CON aux-L is `VAL` `U32` (constructor-tag or Nat in left of a pair).
    pub con_l_val_u32: u64,
    /// CON aux-L is `VAL` `U32` and aux-R is `CON` — classic `CON(VAL tag, CON(…))` cell.
    pub ctor_shaped: u64,
    /// Distinct U32 payloads seen in ctor-shaped left slots (tag-like).
    pub ctor_tag_max: u32,
    pub ctor_tag_distinct: u64,
    /// OPE nodes (template slots that are OPE ports pointing at a node — count nodes with
    /// an OPE principal by: for each node, we don't store the principal. Count OPE ports in
    /// roots/redexes/slots that are OPE, and also… For templates, each binary agent is one
    /// entry in `nodes`; the agent's tag lives on ports that *point* at it. So count unique
    /// addresses that appear as OPE/CON/DUP/SWI payloads.
    pub ope_nodes: u64,
    pub ope_lit_true: u64,
    pub ope_stage0: u64,
    pub ope_stage0_lit: u64,
    pub dup_nodes: u64,
    pub swi_nodes: u64,
    pub defs: u64,
}

impl LayoutEst {
    pub fn observe_book(&mut self, book: &Book) {
        self.defs += book.defs.len() as u64;
        for def in &book.defs {
            self.nodes += def.nodes.len() as u64;
            // Classify each template node by scanning all ports that name it.
            let mut kind = vec![None; def.nodes.len()];
            let mut note = |p: Port| {
                if p.is_node() {
                    let i = p.payload() as usize;
                    if i < kind.len() {
                        kind[i] = Some(p.agent());
                    }
                }
            };
            note(def.root);
            for &(a, b) in &def.redexes {
                note(a);
                note(b);
            }
            for &(l, r) in &def.nodes {
                note(l);
                note(r);
            }
            for (i, (l, r)) in def.nodes.iter().enumerate() {
                match kind[i] {
                    Some(Agent::Con) => {
                        self.con_nodes += 1;
                        if l.tag() == Tag::Val && l.ext() == Kind::U32 as u32 {
                            self.con_l_val_u32 += 1;
                            if r.is_con() {
                                self.ctor_shaped += 1;
                                let tag = l.payload();
                                self.ctor_tag_max = self.ctor_tag_max.max(tag);
                            }
                        }
                    }
                    Some(Agent::Ope) => {
                        self.ope_nodes += 1;
                        // The OPE's ext is on ports that point at this node; recover from any
                        // port that names i.
                        if let Some(ext) = ope_ext_pointing_at(def, i as u32) {
                            if ope_lit(ext) {
                                self.ope_lit_true += 1;
                            }
                            if ope_stage(ext) == 0 {
                                self.ope_stage0 += 1;
                                if ope_lit(ext) {
                                    self.ope_stage0_lit += 1;
                                }
                            }
                        }
                    }
                    Some(Agent::Dup) => self.dup_nodes += 1,
                    Some(Agent::Swi) => self.swi_nodes += 1,
                    _ => {}
                }
            }
        }
        // Distinct ctor tags: second pass
        let mut tags = std::collections::BTreeSet::new();
        for def in &book.defs {
            let mut kind = vec![None; def.nodes.len()];
            let mut note = |p: Port| {
                if p.is_node() {
                    let i = p.payload() as usize;
                    if i < kind.len() {
                        kind[i] = Some(p.agent());
                    }
                }
            };
            note(def.root);
            for &(a, b) in &def.redexes {
                note(a);
                note(b);
            }
            for &(l, r) in &def.nodes {
                note(l);
                note(r);
            }
            for (i, (l, r)) in def.nodes.iter().enumerate() {
                if kind[i] == Some(Agent::Con)
                    && l.tag() == Tag::Val
                    && l.ext() == Kind::U32 as u32
                    && r.is_con()
                {
                    tags.insert(l.payload());
                }
            }
        }
        self.ctor_tag_distinct = tags.len() as u64;
    }

    pub fn absorb(&mut self, other: &LayoutEst) {
        self.nodes += other.nodes;
        self.con_nodes += other.con_nodes;
        self.con_l_val_u32 += other.con_l_val_u32;
        self.ctor_shaped += other.ctor_shaped;
        self.ctor_tag_max = self.ctor_tag_max.max(other.ctor_tag_max);
        self.ctor_tag_distinct += other.ctor_tag_distinct; // sum of per-program distinct (not global)
        self.ope_nodes += other.ope_nodes;
        self.ope_lit_true += other.ope_lit_true;
        self.ope_stage0 += other.ope_stage0;
        self.ope_stage0_lit += other.ope_stage0_lit;
        self.dup_nodes += other.dup_nodes;
        self.swi_nodes += other.swi_nodes;
        self.defs += other.defs;
    }
}

fn ope_ext_pointing_at(def: &crate::net::Def, addr: u32) -> Option<u32> {
    let check = |p: Port| {
        if p.tag() == Tag::Ope && p.payload() == addr {
            Some(p.ext())
        } else {
            None
        }
    };
    if let Some(e) = check(def.root) {
        return Some(e);
    }
    for &(a, b) in &def.redexes {
        if let Some(e) = check(a).or_else(|| check(b)) {
            return Some(e);
        }
    }
    for &(l, r) in &def.nodes {
        if let Some(e) = check(l).or_else(|| check(r)) {
            return Some(e);
        }
    }
    None
}

impl fmt::Display for LayoutEst {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        writeln!(f, "defs {:>12}  template nodes {:>12}", self.defs, self.nodes)?;
        writeln!(
            f,
            "CON nodes {:>8}  L=VAL U32 {:>8}  ctor-shaped CON(VAL U32, CON) {:>8}",
            self.con_nodes, self.con_l_val_u32, self.ctor_shaped
        )?;
        writeln!(
            f,
            "  ctor tag max {:>8}  sum of per-program distinct tags {:>8}",
            self.ctor_tag_max, self.ctor_tag_distinct
        )?;
        writeln!(
            f,
            "OPE nodes {:>8}  lit {:>8}  stage0 {:>8}  stage0+lit {:>8}",
            self.ope_nodes, self.ope_lit_true, self.ope_stage0, self.ope_stage0_lit
        )?;
        writeln!(
            f,
            "DUP nodes {:>8}  SWI nodes {:>8}",
            self.dup_nodes, self.swi_nodes
        )?;
        // Rough savings proposals (not measured interactions):
        writeln!(f, "estimates (static, not runtime):")?;
        writeln!(
            f,
            "  2a numbered CON: ≤{:>8} template nodes removable if each ctor-shaped cell collapses",
            self.ctor_shaped
        )?;
        writeln!(
            f,
            "  2b OPE imm:      ≤{:>8} stage0+lit OPEs already one-shot; further imm-in-ext targets non-lit stage0",
            self.ope_stage0.saturating_sub(self.ope_stage0_lit)
        )?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::load_str;

    #[test]
    fn ctor_shaped_pair_encoding() {
        // Outer CON with U32 on aux L and an inner CON on aux R (constructor encoding).
        let program = load_str(
            "@main = out & @p ~ ((#0u *) out)\n@p = (#1u (x x))",
        )
        .unwrap();
        let mut e = LayoutEst::default();
        e.observe_book(&program.book);
        assert!(e.con_nodes >= 1);
        assert!(e.ctor_shaped >= 1, "expected ctor-shaped, got {e}");
    }
}
