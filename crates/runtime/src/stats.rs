//! Measurements of a run on the single-threaded runtime: interactions per rule, peak live nodes,
//! and span (longest dependency chain of interactions).
//!
//! `Stats` is a `Tracer`, so it costs nothing when a run uses `NoTrace` instead.

use std::fmt;

use crate::net::{Agent, Port, Rule, Tracer};

#[derive(Default)]
pub struct Stats {
    counts: [u64; Rule::ALL.len()], // indexed by `Rule as usize`
    // The most nodes alive between two interactions. Inside an interaction a rule allocates before
    // it frees, so the true peak can be a few nodes higher.
    pub peak_live: usize,
    // Longest chain of interactions: each redex's depth is one more than the max depth of the two
    // ports it consumes (runtime-notes §8, §11.4). Leaves have depth 0.
    pub span: u32,
    // Two `DUP`s meeting at their principal ports: [annihilations, commutations], that is equal and
    // unequal levels. A commutation is where fixed levels could mis-pair copies; the conjecture of
    // `work/quantities.md` §4 is that a program the checker accepts has none of either.
    pub dup_dup: [u64; 2],
}

impl Stats {
    pub fn count(&self, rule: Rule) -> u64 {
        self.counts[rule as usize]
    }

    pub fn total(&self) -> u64 {
        self.counts.iter().sum()
    }
}

impl Tracer for Stats {
    fn interaction(&mut self, a: Port, b: Port) {
        let rule = Rule::of(a, b);
        self.counts[rule as usize] += 1;
        if a.agent() == Agent::Dup && b.agent() == Agent::Dup {
            self.dup_dup[usize::from(rule == Rule::Commute)] += 1;
        }
    }

    fn live(&mut self, nodes: usize) {
        self.peak_live = self.peak_live.max(nodes);
    }

    const SPAN: bool = true;

    fn span(&mut self, depth: u32) {
        self.span = self.span.max(depth);
    }
}

// One line per rule that fired, then the totals.
impl fmt::Display for Stats {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let total = self.total();
        for rule in Rule::ALL {
            let n = self.count(rule);
            if n > 0 {
                let percent = 100.0 * n as f64 / total as f64;
                writeln!(f, "{:<12}{n:>12}  {percent:5.1}%", format!("{rule:?}"))?;
            }
        }
        writeln!(f, "{:<12}{total:>12}", "total")?;
        if self.dup_dup != [0, 0] {
            writeln!(f, "{:<12}{:>12}  ({} annihilate, {} commute)", "dup-dup", self.dup_dup[0] + self.dup_dup[1], self.dup_dup[0], self.dup_dup[1])?;
        }
        writeln!(f, "{:<12}{:>12}", "peak live", self.peak_live)?;
        write!(f, "{:<12}{:>12}", "span", self.span)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::singlethread::{boot, reduce};
    use crate::syntax::load_str;

    fn stats(src: &str) -> Stats {
        let program = load_str(src).unwrap();
        let (mut net, _) = boot(&program.book, program.id("main").unwrap());
        let mut stats = Stats::default();
        reduce(&mut net, &program.book, &mut stats);
        stats
    }

    #[test]
    fn counts_dups_meeting_head_on() {
        // Equal levels annihilate; unequal levels commute.
        let s = stats("@main = out & {1 out *} ~ {1 #5 *}");
        assert_eq!(s.dup_dup, [1, 0]);
        let s = stats("@main = out & {1 out *} ~ {2 #5 *}");
        assert_eq!(s.dup_dup[1], 1);
        // A DUP meeting a CON is not counted.
        let s = stats("@main = out & {1 out *} ~ (#5 *)");
        assert_eq!(s.dup_dup, [0, 0]);
    }

    #[test]
    fn counts_each_rule() {
        // λx.x applied to #7: one annihilation.
        let s = stats("@main = out & (a a) ~ (#7 out)");
        assert_eq!((s.count(Rule::Annihilate), s.total()), (1, 1));

        // Expanding @id binds its argument in place: the root `(x x)` is fused with the argument
        // CON, so there is no annihilation at all (runtime-notes §5, "Fused calls").
        let s = stats("@main = out & @id ~ (#4u out)\n@id = (x x)");
        assert_eq!(
            (s.count(Rule::Expand), s.count(Rule::Annihilate), s.total()),
            (1, 0, 1)
        );

        // One OPE step when the template put a VAL in aux L (static literal / one-shot OPER).
        let s = stats("@main = out & #3 ~ $(.LT  #5 out)");
        assert_eq!((s.count(Rule::Operate), s.total()), (1, 1));
        // Two steps when the second operand is a wire (no static literal bit).
        let s = stats("@main = out & #3 ~ $(.LT  x out) & x ~ #5");
        assert_eq!((s.count(Rule::Operate), s.total()), (2, 2));

        // ERA meeting ERA does nothing, and is counted as a leaf erasure.
        let s = stats("@main = out & @f ~ ((#4u *) out)\n@f = ((n *) n)");
        assert_eq!(s.count(Rule::EraseLeaf), 1);
        assert_eq!(s.count(Rule::IllTyped), 0);
    }

    #[test]
    fn one_shot_oper_bills_oper_oneshot() {
        let program = load_str("@main = out & #3 ~ $(.LT  #5 out)").unwrap();
        let (mut net, _) = boot(&program.book, program.id("main").unwrap());
        let mut stats = Stats::default();
        reduce(&mut net, &program.book, &mut stats);
        assert_eq!(stats.count(Rule::Operate), 1);
        assert_eq!(net.fused.oper_oneshot, 1);
        assert_eq!(net.fused.packed(), 1);
        // Wire operand: two-step OPER, no oneshot packing.
        let program = load_str("@main = out & #3 ~ $(.LT  x out) & x ~ #5").unwrap();
        let (mut net, _) = boot(&program.book, program.id("main").unwrap());
        let mut stats = Stats::default();
        reduce(&mut net, &program.book, &mut stats);
        assert_eq!(stats.count(Rule::Operate), 2);
        assert_eq!(net.fused.oper_oneshot, 0);
    }

    #[test]
    fn peak_live_includes_the_start() {
        // Before the annihilation, the probe node and the two CONs are alive. After it, only the probe.
        let s = stats("@main = out & (a a) ~ (#7 out)");
        assert_eq!(s.peak_live, 3);
    }

    #[test]
    fn span_is_the_longest_chain() {
        // One annihilation: depth 1.
        let s = stats("@main = out & (a a) ~ (#7 out)");
        assert_eq!(s.span, 1);

        // A fused call: the Expand binds the argument itself, so the chain is one interaction.
        let s = stats("@main = out & @id ~ (#4u out)\n@id = (x x)");
        assert_eq!(s.span, 1);
        assert_eq!(s.total(), 1);
    }
}
