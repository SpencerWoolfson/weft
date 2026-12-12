//! Expand a selection network into binder steps for desugar / deferred macros.
//!
//! [`plan_top_k`] walks [`crate::network::generate_top_k`] and marks which compare outputs are
//! live. A dead `min` (loser never used again) is not bound — emit only `max` so the loser is
//! consumed there instead of computed and ERA'd later (gap-closing B3).

use std::collections::HashSet;

use crate::network::{self, Pair};

/// One compare-exchange after input bindings, with versions of each channel name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompareStep {
    pub small: usize,
    pub large: usize,
    pub small_in: usize,
    pub large_in: usize,
    pub small_out: usize,
    pub large_out: usize,
    /// When false, only bind `max` to `large_out`; `small_out` is dead (mid-network erase).
    pub keep_min: bool,
}

/// Plan for placing the k largest on channels `n - k .. n - 1` (increasing).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TopKPlan {
    pub n: usize,
    pub k: usize,
    /// Final version index of each channel after every compare.
    pub final_version: Vec<usize>,
    pub compares: Vec<CompareStep>,
}

/// Build the live/dead compare plan for `(top k)` on `n` channels.
pub fn plan_top_k(n: usize, k: usize) -> TopKPlan {
    assert!(k >= 1 && k <= n, "k must be between 1 and n");
    let net = network::generate_top_k(n, k);
    debug_assert!(net.channels().iter().copied().eq(0..n));

    let mut version = vec![0usize; n];
    let mut compares = Vec::new();
    for layer in net.layers() {
        for pair in layer.pairs() {
            let Pair { small: s, large: l } = *pair;
            let small_in = version[s];
            let large_in = version[l];
            version[s] += 1;
            version[l] += 1;
            compares.push(CompareStep {
                small: s,
                large: l,
                small_in,
                large_in,
                small_out: version[s],
                large_out: version[l],
                keep_min: true,
            });
        }
    }
    let final_version = version;

    // Names that must exist: the k output channels at their final versions.
    let mut used: HashSet<(usize, usize)> = HashSet::new();
    for (channel, &ver) in final_version.iter().enumerate().skip(n - k).take(k) {
        used.insert((channel, ver));
    }

    // Walk compares backward: an output that is never used need not be bound.
    for step in compares.iter_mut().rev() {
        let min_used = used.contains(&(step.small, step.small_out));
        let max_used = used.contains(&(step.large, step.large_out));
        step.keep_min = min_used;
        if min_used || max_used {
            used.insert((step.small, step.small_in));
            used.insert((step.large, step.large_in));
        }
    }

    TopKPlan {
        n,
        k,
        final_version,
        compares,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn top1_of_four_drops_every_min() {
        let plan = plan_top_k(4, 1);
        assert!(plan.compares.iter().all(|c| !c.keep_min));
        assert_eq!(plan.compares.len(), 3); // n - 1
    }

    #[test]
    fn top3_of_eight_has_some_live_mins() {
        let plan = plan_top_k(8, 3);
        assert!(plan.compares.iter().any(|c| c.keep_min));
        assert!(plan.compares.iter().any(|c| !c.keep_min));
        assert_eq!(plan.final_version.len(), 8);
    }
}
