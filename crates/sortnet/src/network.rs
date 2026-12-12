//! Sorting networks as a list of layers.
//!
//! A layer is a set of pairs. No channel is in two pairs of the same layer, so that
//! layer can run at once. The channels are one finite set, the network's size.
//! [`Promise`] is a claim about the output in channel order, and the builders use
//! that claim to make a bigger network from smaller ones.
//!
//! Each pair still has a direction: `small` receives the lesser value and `large`
//! the greater. A layer can mix directions. The promise belongs to the whole network.
//!
//! Nothing here emits `.ic` or calls a runtime. [`crate::emit`] is the flat
//! bitonic emitter.

use std::collections::HashMap;
use std::fmt;

/// What a builder claims about the values, read in channel order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Promise {
    /// `channels[0] <= channels[1] <= …`
    Increasing,
    /// `channels[0] >= channels[1] >= …`
    Decreasing,
    /// Rises and then falls, or a rotation of such a sequence.
    Bitonic,
}

/// One compare-exchange. `small` receives the lesser value and `large` the greater.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Pair {
    pub small: usize,
    pub large: usize,
}

impl Pair {
    pub fn new(small: usize, large: usize) -> Result<Self, BuildError> {
        if small == large {
            return Err(BuildError::SameChannel { channel: small });
        }
        Ok(Self { small, large })
    }
}

/// Pairs that share no channel, so they can run in one step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layer {
    pairs: Vec<Pair>,
}

impl Layer {
    pub fn pairs(&self) -> &[Pair] {
        &self.pairs
    }

    pub fn from_pairs(pairs: Vec<Pair>) -> Result<Self, BuildError> {
        let mut seen = Vec::new();
        for pair in &pairs {
            if pair.small == pair.large {
                return Err(BuildError::SameChannel {
                    channel: pair.small,
                });
            }
            for channel in [pair.small, pair.large] {
                if seen.contains(&channel) {
                    return Err(BuildError::SharedChannel { channel });
                }
                seen.push(channel);
            }
        }
        let mut pairs = pairs;
        pairs.sort_by_key(|pair| (pair.small, pair.large));
        Ok(Self { pairs })
    }
}

/// Why a network could not be built.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BuildError {
    SameChannel {
        channel: usize,
    },
    SharedChannel {
        channel: usize,
    },
    DuplicateChannel {
        channel: usize,
    },
    MissingChannel {
        channel: usize,
    },
    ChannelMismatch,
    ChannelsOverlap {
        channel: usize,
    },
    /// Shrinking tries every 0-1 input, and there are `2^channels` of them.
    TooWide {
        channels: usize,
        limit: usize,
    },
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BuildError::SameChannel { channel } => {
                write!(f, "a pair needs two channels, and both ends are {channel}")
            }
            BuildError::SharedChannel { channel } => {
                write!(f, "channel {channel} is in two pairs of one layer")
            }
            BuildError::DuplicateChannel { channel } => {
                write!(f, "channel {channel} is listed twice in the network's size")
            }
            BuildError::MissingChannel { channel } => {
                write!(f, "channel {channel} is not in the network's size")
            }
            BuildError::ChannelMismatch => {
                write!(f, "the two networks are not the same size")
            }
            BuildError::ChannelsOverlap { channel } => {
                write!(f, "channel {channel} is in both networks")
            }
            BuildError::TooWide { channels, limit } => {
                write!(
                    f,
                    "shrinking {channels} channels needs every 0-1 input, and the limit is {limit}"
                )
            }
        }
    }
}

impl std::error::Error for BuildError {}

/// A list of layers over one set of channels, with a promise about the output.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Network {
    channels: Vec<usize>,
    layers: Vec<Layer>,
    promise: Promise,
}

/// Past this many channels, `2^n` no longer fits a shrink we want to run by default.
pub const SHRINK_LIMIT: usize = 20;

impl Network {
    pub fn channels(&self) -> &[usize] {
        &self.channels
    }

    pub fn layers(&self) -> &[Layer] {
        &self.layers
    }

    pub fn promise(&self) -> Promise {
        self.promise
    }

    /// The number of layers. This is the span.
    pub fn depth(&self) -> usize {
        self.layers.len()
    }

    /// The number of pairs. This is the work.
    pub fn comparator_count(&self) -> usize {
        self.layers.iter().map(|layer| layer.pairs.len()).sum()
    }

    pub fn identity(channels: &[usize], promise: Promise) -> Result<Self, BuildError> {
        Self::from_layers(channels, Vec::new(), promise)
    }

    pub fn from_layers(
        channels: &[usize],
        layers: Vec<Layer>,
        promise: Promise,
    ) -> Result<Self, BuildError> {
        let channels = normalize(channels)?;
        let layers: Vec<_> = layers
            .into_iter()
            .filter(|layer| !layer.pairs.is_empty())
            .collect();
        for layer in &layers {
            for pair in &layer.pairs {
                for channel in [pair.small, pair.large] {
                    if channels.binary_search(&channel).is_err() {
                        return Err(BuildError::MissingChannel { channel });
                    }
                }
            }
        }
        Ok(Self {
            channels,
            layers,
            promise,
        })
    }

    /// Place `next` after `self`. The result's promise is `next`'s promise.
    ///
    /// The channels must be the same set. The caller is who knows that `self`'s
    /// output is the input `next` expects.
    pub fn compose(mut self, next: Network) -> Result<Network, BuildError> {
        if self.channels != next.channels {
            return Err(BuildError::ChannelMismatch);
        }
        self.layers.extend(next.layers);
        self.promise = next.promise;
        Ok(self)
    }

    /// Run both networks at once. Their channels must be disjoint.
    ///
    /// `promise` is the claim about the two outputs side by side. An increasing
    /// half followed by a decreasing half is bitonic. A claim that is only an
    /// intermediate is replaced when the result is [`compose`](Self::compose)d
    /// with whatever comes next, because compose keeps the second promise.
    pub fn beside(self, other: Network, promise: Promise) -> Result<Network, BuildError> {
        if let Some(&channel) = self
            .channels
            .iter()
            .find(|c| other.channels.binary_search(c).is_ok())
        {
            return Err(BuildError::ChannelsOverlap { channel });
        }
        let mut channels = self.channels;
        let left = self.layers;
        channels.extend(&other.channels);
        channels.sort_unstable();
        let depth = left.len().max(other.layers.len());
        let mut layers = Vec::with_capacity(depth);
        for i in 0..depth {
            let mut pairs = Vec::new();
            if let Some(layer) = left.get(i) {
                pairs.extend_from_slice(&layer.pairs);
            }
            if let Some(layer) = other.layers.get(i) {
                pairs.extend_from_slice(&layer.pairs);
            }
            if !pairs.is_empty() {
                layers.push(Layer::from_pairs(pairs)?);
            }
        }
        Ok(Network {
            channels,
            layers,
            promise,
        })
    }

    /// Move every channel up by `by`. This places a network onto a later block of channels.
    pub fn shift(self, by: usize) -> Network {
        Network {
            channels: self.channels.into_iter().map(|c| c + by).collect(),
            layers: self
                .layers
                .into_iter()
                .map(|layer| Layer {
                    pairs: layer
                        .pairs
                        .into_iter()
                        .map(|pair| Pair {
                            small: pair.small + by,
                            large: pair.large + by,
                        })
                        .collect(),
                })
                .collect(),
            promise: self.promise,
        }
    }

    /// Move each pair into the earliest layer that does not already use either channel.
    ///
    /// A pair stays after every earlier pair that shares a channel with it. Pairs
    /// that do not share a channel land in the same layer.
    pub fn lower(&self) -> Network {
        let mut last_layer: HashMap<usize, usize> = HashMap::new();
        let mut built: Vec<Vec<Pair>> = Vec::new();
        for layer in &self.layers {
            for pair in &layer.pairs {
                let earliest = [pair.small, pair.large]
                    .into_iter()
                    .filter_map(|channel| last_layer.get(&channel).copied())
                    .max()
                    .map(|layer| layer + 1)
                    .unwrap_or(0);
                if earliest == built.len() {
                    built.push(Vec::new());
                }
                built[earliest].push(*pair);
                last_layer.insert(pair.small, earliest);
                last_layer.insert(pair.large, earliest);
            }
        }
        let layers = built
            .into_iter()
            .map(|pairs| {
                Layer::from_pairs(pairs).expect("lower keeps the channels of a layer disjoint")
            })
            .collect();
        Network {
            channels: self.channels.clone(),
            layers,
            promise: self.promise,
        }
    }

    /// Delete pairs that cannot change a 0-1 input.
    ///
    /// After the pairs before it, a pair is redundant when every reachable 0-1
    /// output already has the lesser value on `small`. Deleting it leaves the
    /// outputs unchanged. The zero-one principle says that is every input, not
    /// only the inputs made of 0 and 1.
    pub fn shrink(&self) -> Result<Network, BuildError> {
        let width = self.channels.len();
        if width > SHRINK_LIMIT {
            return Err(BuildError::TooWide {
                channels: width,
                limit: SHRINK_LIMIT,
            });
        }
        let index: HashMap<usize, usize> = self
            .channels
            .iter()
            .enumerate()
            .map(|(i, c)| (*c, i))
            .collect();
        let mut reachable: Vec<u32> = (0..(1u32 << width)).collect();
        let mut kept = Vec::new();
        for layer in &self.layers {
            for pair in &layer.pairs {
                let small = index[&pair.small];
                let large = index[&pair.large];
                let redundant = reachable
                    .iter()
                    .all(|mask| bit(*mask, small) <= bit(*mask, large));
                if redundant {
                    continue;
                }
                kept.push(*pair);
                for mask in &mut reachable {
                    if bit(*mask, small) > bit(*mask, large) {
                        *mask = swap_bits(*mask, small, large);
                    }
                }
                reachable.sort_unstable();
                reachable.dedup();
            }
        }
        Ok(sequence(&self.channels, &kept, self.promise).lower())
    }

    /// Apply the pairs to `values`, indexed by channel number.
    ///
    /// The order is the numeric order of the value type. Signedness is not decided
    /// here: a later emitter sets that bit on the compare operation.
    pub fn sort_u32(&self, values: &mut [u32]) {
        let need = self
            .channels
            .iter()
            .copied()
            .max()
            .map(|c| c + 1)
            .unwrap_or(0);
        assert!(
            values.len() >= need,
            "the slice has {} entries and the channels go up to {need}",
            values.len()
        );
        for layer in &self.layers {
            for pair in &layer.pairs {
                let (lesser, greater) = (values[pair.small], values[pair.large]);
                if lesser > greater {
                    values[pair.small] = greater;
                    values[pair.large] = lesser;
                }
            }
        }
    }

    fn without_high_channels(&self, n: usize) -> Network {
        let channels: Vec<_> = self.channels.iter().copied().filter(|c| *c < n).collect();
        let layers = self
            .layers
            .iter()
            .filter_map(|layer| {
                let pairs: Vec<_> = layer
                    .pairs
                    .iter()
                    .copied()
                    .filter(|pair| pair.small < n && pair.large < n)
                    .collect();
                if pairs.is_empty() {
                    None
                } else {
                    Some(Layer { pairs })
                }
            })
            .collect();
        Network {
            channels,
            layers,
            promise: self.promise,
        }
    }
}

fn normalize(channels: &[usize]) -> Result<Vec<usize>, BuildError> {
    let mut channels = channels.to_vec();
    channels.sort_unstable();
    if let Some(window) = channels.windows(2).find(|window| window[0] == window[1]) {
        return Err(BuildError::DuplicateChannel { channel: window[0] });
    }
    Ok(channels)
}

fn sequence(channels: &[usize], pairs: &[Pair], promise: Promise) -> Network {
    let layers = pairs
        .iter()
        .map(|pair| Layer::from_pairs(vec![*pair]).expect("a single pair shares no channel"))
        .collect();
    Network::from_layers(channels, layers, promise).expect("the pairs belong to the channel set")
}

fn bit(mask: u32, index: usize) -> u32 {
    (mask >> index) & 1
}

fn swap_bits(mask: u32, i: usize, j: usize) -> u32 {
    let left = bit(mask, i);
    let right = bit(mask, j);
    let mut mask = mask & !(1 << i) & !(1 << j);
    mask |= left << j;
    mask |= right << i;
    mask
}

fn on_channels(channels: &[usize], pairs: Vec<Pair>, promise: Promise) -> Network {
    if pairs.is_empty() {
        return Network::identity(channels, promise).expect("the channel set has no duplicates");
    }
    let layer = Layer::from_pairs(pairs).expect("the pairs in one merge layer are disjoint");
    Network::from_layers(channels, vec![layer], promise)
        .expect("the pairs belong to the channel set")
}

/// The size-optimal network, when this module has it stored.
///
/// The lists for 2..=8 channels are the ones in Knuth. The 16-channel list is the
/// 60-comparator network of depth 10. Every pair puts the lesser value on the
/// lower index.
pub fn known(n: usize) -> Option<Network> {
    let groups: &[&[(usize, usize)]] = match n {
        1 => return Network::identity(&[0], Promise::Increasing).ok(),
        2 => &[&[(0, 1)]],
        3 => &[&[(0, 2)], &[(0, 1)], &[(1, 2)]],
        4 => &[&[(0, 2), (1, 3)], &[(0, 1), (2, 3)], &[(1, 2)]],
        5 => &[
            &[(0, 3), (1, 4)],
            &[(0, 2), (1, 3)],
            &[(0, 1), (2, 4)],
            &[(1, 2), (3, 4)],
            &[(2, 3)],
        ],
        6 => &[
            &[(0, 5), (1, 3), (2, 4)],
            &[(1, 2), (3, 4)],
            &[(0, 3), (2, 5)],
            &[(0, 1), (2, 3), (4, 5)],
            &[(1, 2), (3, 4)],
        ],
        7 => &[
            &[(0, 6), (2, 3), (4, 5)],
            &[(0, 2), (1, 4), (3, 6)],
            &[(0, 1), (2, 5), (3, 4)],
            &[(1, 2), (4, 6)],
            &[(2, 3), (4, 5)],
            &[(1, 2), (3, 4), (5, 6)],
        ],
        8 => &[
            &[(0, 2), (1, 3), (4, 6), (5, 7)],
            &[(0, 4), (1, 5), (2, 6), (3, 7)],
            &[(0, 1), (2, 3), (4, 5), (6, 7)],
            &[(2, 4), (3, 5)],
            &[(1, 4), (3, 6)],
            &[(1, 2), (3, 4), (5, 6)],
        ],
        16 => &[
            &[
                (0, 13),
                (1, 12),
                (2, 15),
                (3, 14),
                (4, 8),
                (5, 6),
                (7, 11),
                (9, 10),
            ],
            &[
                (0, 5),
                (1, 7),
                (2, 9),
                (3, 4),
                (6, 13),
                (8, 14),
                (10, 15),
                (11, 12),
            ],
            &[
                (0, 1),
                (2, 3),
                (4, 5),
                (6, 8),
                (7, 9),
                (10, 11),
                (12, 13),
                (14, 15),
            ],
            &[
                (0, 2),
                (1, 3),
                (4, 10),
                (5, 11),
                (6, 7),
                (8, 9),
                (12, 14),
                (13, 15),
            ],
            &[(1, 2), (3, 12), (4, 6), (5, 7), (8, 10), (9, 11), (13, 14)],
            &[(1, 4), (2, 6), (5, 8), (7, 10), (9, 13), (11, 14)],
            &[(2, 4), (3, 6), (9, 12), (11, 13)],
            &[(3, 5), (6, 8), (7, 9), (10, 12)],
            &[(3, 4), (5, 6), (7, 8), (9, 10), (11, 12)],
            &[(6, 7), (8, 9)],
        ],
        _ => return None,
    };
    Some(table(n, groups))
}

fn table(n: usize, groups: &[&[(usize, usize)]]) -> Network {
    let channels: Vec<usize> = (0..n).collect();
    let layers = groups
        .iter()
        .map(|group| {
            let pairs = group
                .iter()
                .map(|&(small, large)| Pair { small, large })
                .collect();
            Layer::from_pairs(pairs).expect("a stored layer has disjoint channels")
        })
        .collect();
    Network::from_layers(&channels, layers, Promise::Increasing)
        .expect("a stored network uses channels 0..n")
}

/// Sort `n` channels, a power of two. The low half ends increasing and the high
/// half ends decreasing, which makes the join bitonic, and the merge finishes
/// in the direction of `promise`.
pub fn bitonic(n: usize, promise: Promise) -> Network {
    assert!(
        n.is_power_of_two() && n >= 1,
        "a bitonic network needs a power-of-two length"
    );
    assert!(
        matches!(promise, Promise::Increasing | Promise::Decreasing),
        "a bitonic sorter finishes increasing or decreasing"
    );
    let channels: Vec<usize> = (0..n).collect();
    bitonic_sort(&channels, promise)
}

fn bitonic_sort(channels: &[usize], promise: Promise) -> Network {
    if channels.len() <= 1 {
        return Network::identity(channels, promise)
            .expect("a slice of channels has no duplicates");
    }
    let half = channels.len() / 2;
    let low = bitonic_sort(&channels[..half], Promise::Increasing);
    let high = bitonic_sort(&channels[half..], Promise::Decreasing);
    let joined = low
        .beside(high, Promise::Bitonic)
        .expect("the two halves use different channels");
    joined
        .compose(bitonic_merge(channels, promise))
        .expect("the merge uses the same channels")
}

fn bitonic_merge(channels: &[usize], promise: Promise) -> Network {
    if channels.len() <= 1 {
        return Network::identity(channels, promise)
            .expect("a slice of channels has no duplicates");
    }
    let half = channels.len() / 2;
    let increasing = promise == Promise::Increasing;
    let pairs = (0..half)
        .map(|i| {
            let (a, b) = (channels[i], channels[i + half]);
            if increasing {
                Pair { small: a, large: b }
            } else {
                Pair { small: b, large: a }
            }
        })
        .collect();
    let first = on_channels(channels, pairs, promise);
    let rest = bitonic_merge(&channels[..half], promise)
        .beside(bitonic_merge(&channels[half..], promise), promise)
        .expect("the two merge halves use different channels");
    first
        .compose(rest)
        .expect("the merge halves cover the same channels")
}

/// Batcher's odd-even mergesort. `n` is a power of two, and the output is increasing.
///
/// Both halves are sorted increasing. The merge, not the join, is what makes the
/// whole list increasing.
pub fn odd_even(n: usize) -> Network {
    assert!(
        n.is_power_of_two() && n >= 1,
        "odd-even merge needs a power-of-two length"
    );
    odd_even_sort(0, n)
}

fn odd_even_sort(lo: usize, n: usize) -> Network {
    if n == 1 {
        return Network::identity(&[lo], Promise::Increasing).expect("one channel");
    }
    let half = n / 2;
    let low = odd_even_sort(lo, half);
    let high = odd_even_sort(lo + half, half);
    let halves = low
        .beside(high, Promise::Increasing)
        .expect("the two halves use different channels");
    halves
        .compose(odd_even_merge(lo, n, 1))
        .expect("the merge uses the same channels")
}

/// Merge two adjacent increasing runs of length `n/2`, starting at `lo`.
/// `n` is a power of two and `r` is the stride, 1 at the top call.
fn odd_even_merge(lo: usize, n: usize, r: usize) -> Network {
    let step = r * 2;
    if step < n {
        let even = odd_even_merge(lo, n, step);
        let odd = odd_even_merge(lo + r, n, step);
        let parallel = even
            .beside(odd, Promise::Increasing)
            .expect("the even and odd channels are disjoint");
        let mut pairs = Vec::new();
        let mut i = lo + r;
        while i + r < lo + n {
            pairs.push(Pair {
                small: i,
                large: i + r,
            });
            i += step;
        }
        let step_net = on_channels(&parallel.channels, pairs, Promise::Increasing);
        parallel
            .compose(step_net)
            .expect("the joining layer uses the same channels")
    } else {
        on_channels(
            &[lo, lo + r],
            vec![Pair {
                small: lo,
                large: lo + r,
            }],
            Promise::Increasing,
        )
    }
}

/// Widen a network on a prefix of `0..n` so it can compose with an `n`-channel neighbour.
fn widen(net: Network, n: usize) -> Network {
    let channels: Vec<_> = (0..n).collect();
    Network::from_layers(&channels, net.layers().to_vec(), net.promise())
        .expect("pairs of a prefix network stay inside 0..n")
}

/// Place the maximum of `n` channels onto channel `n - 1` with a single-elimination bracket.
///
/// Every non-maximum must lose once, so this uses `n - 1` comparators — Knuth §5.3.4,
/// `Û₁(n) = n − 1`. Depth is `⌈log₂ n⌉`. This is the size optimum for selecting the largest;
/// the bracket shape is the usual knockout tree, not a claim about depth among all layouts.
fn single_elimination(n: usize) -> Network {
    assert!(n >= 1, "a bracket needs at least one channel");
    let channels: Vec<_> = (0..n).collect();
    if n == 1 {
        return Network::identity(&channels, Promise::Increasing)
            .expect("one channel has no duplicates");
    }
    let mid = n / 2;
    let left = single_elimination(mid);
    let right = single_elimination(n - mid).shift(mid);
    let both = left
        .beside(right, Promise::Increasing)
        .expect("the two halves use disjoint channels");
    let final_cmp = sequence(
        &channels,
        &[Pair {
            small: mid - 1,
            large: n - 1,
        }],
        Promise::Increasing,
    );
    widen(both, n)
        .compose(final_cmp)
        .expect("both halves and the final compare use 0..n")
        .lower()
}

/// Top-k by peeling successive single-elimination brackets.
///
/// After the maximum sits on channel `n - 1`, the same construction on the first `n - 1`
/// channels places the second-largest on `n - 2`, and so on. For `k = 1` this is one
/// knockout; for `k = 2` it is two (a double peel). Work is
/// `(n - 1) + (n - 2) + … + (n - k) = k·n − k(k + 1)/2` — correct and often cheap for
/// small `k`, never claimed as the best `(n, k)` network (Knuth §5.3.4; best counts are
/// research). The high `k` channels come out in increasing order.
fn top_k_by_brackets(n: usize, k: usize) -> Network {
    assert!(k >= 1 && k <= n, "k must be between 1 and n");
    if k == 1 {
        return single_elimination(n);
    }
    let first = single_elimination(n);
    let rest = top_k_by_brackets(n - 1, k - 1);
    // Do not `lower` across peels: a later bracket may use channels the previous
    // tournament still needs, and lowering would slide those pairs too early.
    first
        .compose(widen(rest, n))
        .expect("the peel and the recursive top-(k-1) share 0..n")
}

/// Stored `(n, k)` selection networks — small cited / **0-1-checked** special cases only.
///
/// Prefer adding a literature table here over inventing a “best” generator. The wave-2
/// eight-comparator `(8, 3)` list failed exhaustive 0-1 checks (B1a, 2026-11-15) and was
/// removed; until a verified table returns, `(8, 3)` uses [`top_k_by_brackets`] (18 comps).
fn known_top_k(_n: usize, _k: usize) -> Option<Network> {
    None
}

/// Place the **k** largest inputs on channels `n - k` … `n - 1` in increasing order.
///
/// Loser channels may hold arbitrary values. Construction order (B1a):
/// 1. `k = n` → full [`generate`]
/// 2. a [`known_top_k`] table when present
/// 3. successive single-elimination brackets ([`top_k_by_brackets`])
/// 4. else full [`generate`] when that uses fewer (or equal) comparators — correct, not minimal
///
/// Best selection networks are hard (Knuth §5.3.4). This never invents an unverified “optimal”
/// generalizer; it only uses stored cases, knockout peels, and the sorting-network fallback.
pub fn generate_top_k(n: usize, k: usize) -> Network {
    assert!(k >= 1 && k <= n, "k must be between 1 and n");
    if k == n {
        return generate(n);
    }
    if let Some(net) = known_top_k(n, k) {
        return net;
    }
    let brackets = top_k_by_brackets(n, k);
    let full = generate(n);
    if brackets.comparator_count() < full.comparator_count() {
        brackets
    } else {
        full
    }
}

/// The network for `n` channels.
///
/// Sizes this module stores come from [`known`]. A larger power of two sorts its
/// two halves and joins them with Batcher's odd-even merge, then lowers each pair
/// into the earliest layer that will take it. Any other size builds the next power
/// of two and drops every pair that touches a padded channel. The padding stands
/// for a value larger than every real input, and every stored or merged pair puts
/// the lesser value on the lower index, so those pairs never move a real input.
pub fn generate(n: usize) -> Network {
    assert!(n >= 1, "a network needs at least one channel");
    if let Some(net) = known(n) {
        return net;
    }
    let width = n.next_power_of_two();
    let full = match known(width) {
        Some(net) => net,
        None => halves_then_merge(width),
    };
    if width == n {
        return full;
    }
    let cut = full.without_high_channels(n).lower();
    if n <= SHRINK_LIMIT {
        cut.shrink().expect("n is within the shrink limit")
    } else {
        cut
    }
}

fn halves_then_merge(n: usize) -> Network {
    let half = n / 2;
    let low = generate(half);
    let high = generate(half).shift(half);
    let halves = low
        .beside(high, Promise::Increasing)
        .expect("the two halves use different channels");
    halves
        .compose(odd_even_merge(0, n, 1))
        .expect("the merge covers both halves")
        .lower()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn assert_sorts_up(net: &Network) {
        let n = net.channels().len();
        assert!(n <= 16, "the exhaustive check stops at 16 channels");
        assert_eq!(net.channels(), &(0..n).collect::<Vec<_>>());
        assert_eq!(net.promise(), Promise::Increasing);
        for mask in 0..(1u32 << n) {
            let mut values: Vec<u32> = (0..n).map(|i| (mask >> i) & 1).collect();
            let mut expect = values.clone();
            expect.sort_unstable();
            net.sort_u32(&mut values);
            assert_eq!(values, expect, "n={n} mask={mask}");
        }
    }

    #[test]
    fn known_networks_match_the_published_sizes() {
        let expect = [
            (1, 0, 0),
            (2, 1, 1),
            (3, 3, 3),
            (4, 5, 3),
            (5, 9, 5),
            (6, 12, 5),
            (7, 16, 6),
            (8, 19, 6),
            (16, 60, 10),
        ];
        for (n, comparators, depth) in expect {
            let net = known(n).expect("this size is stored");
            assert_eq!(net.comparator_count(), comparators, "n={n}");
            assert_eq!(net.depth(), depth, "n={n}");
            assert_sorts_up(&net);
        }
        assert!(known(9).is_none());
    }

    #[test]
    fn generated_networks_sort_every_bit_pattern_through_16() {
        for n in 1..=16 {
            let net = generate(n);
            if let Some(stored) = known(n) {
                assert_eq!(net, stored);
            }
            assert_sorts_up(&net);
        }
    }

    #[test]
    fn generate_uses_the_table_then_the_merge() {
        assert_eq!(generate(8).comparator_count(), 19);
        assert_eq!(generate(16).comparator_count(), 60);
        let net = generate(32);
        assert_eq!(net.comparator_count(), 185);
        assert_eq!(net.promise(), Promise::Increasing);
        let mut values: Vec<u32> = (0..32).rev().collect();
        net.sort_u32(&mut values);
        assert_eq!(values, (0..32).collect::<Vec<_>>());
    }

    #[test]
    fn odd_even_matches_batchers_counts() {
        assert_eq!(odd_even(2).comparator_count(), 1);
        assert_eq!(odd_even(4).comparator_count(), 5);
        assert_eq!(odd_even(8).comparator_count(), 19);
        assert_eq!(odd_even(8).depth(), 6);
        assert_eq!(odd_even(16).comparator_count(), 63);
        assert_sorts_up(&odd_even(8));
    }

    #[test]
    fn bitonic_sorts_either_way() {
        let up = bitonic(8, Promise::Increasing);
        assert_eq!(up.comparator_count(), 24);
        assert_sorts_up(&up);

        let down = bitonic(4, Promise::Decreasing);
        assert_eq!(down.layers()[0].pairs().len(), 2);
        assert!(
            down.layers()[0]
                .pairs()
                .contains(&Pair { small: 0, large: 1 })
        );
        assert!(
            down.layers()[0]
                .pairs()
                .contains(&Pair { small: 3, large: 2 })
        );
        for mask in 0..16 {
            let mut values: Vec<u32> = (0..4).map(|i| (mask >> i) & 1).collect();
            let mut expect = values.clone();
            expect.sort_unstable_by(|a, b| b.cmp(a));
            down.sort_u32(&mut values);
            assert_eq!(values, expect, "mask={mask}");
        }
    }

    #[test]
    fn lower_packs_pairs_that_share_no_channel() {
        let flat = Network::from_layers(
            &[0, 1, 2, 3],
            vec![
                Layer::from_pairs(vec![Pair::new(0, 1).unwrap()]).unwrap(),
                Layer::from_pairs(vec![Pair::new(2, 3).unwrap()]).unwrap(),
                Layer::from_pairs(vec![Pair::new(1, 2).unwrap()]).unwrap(),
            ],
            Promise::Increasing,
        )
        .unwrap();
        let lowered = flat.lower();
        assert_eq!(lowered.depth(), 2);
        assert_eq!(lowered.layers()[0].pairs().len(), 2);
        assert_eq!(lowered.comparator_count(), 3);
    }

    #[test]
    fn shrink_drops_a_second_copy_of_a_sorter() {
        let once = odd_even(4);
        let twice = once.clone().compose(once.clone()).unwrap();
        assert_eq!(twice.comparator_count(), 10);
        let shrunk = twice.shrink().unwrap();
        assert_eq!(shrunk.comparator_count(), once.comparator_count());
        assert_sorts_up(&shrunk);
    }

    #[test]
    fn the_builders_reject_a_layer_that_reuses_a_channel() {
        let err = Layer::from_pairs(vec![
            Pair { small: 0, large: 1 },
            Pair { small: 1, large: 2 },
        ]);
        assert_eq!(err, Err(BuildError::SharedChannel { channel: 1 }));
        assert_eq!(Pair::new(2, 2), Err(BuildError::SameChannel { channel: 2 }));

        let two = known(2).unwrap();
        assert!(matches!(
            two.clone().beside(two, Promise::Increasing),
            Err(BuildError::ChannelsOverlap { channel: 0 })
        ));
        assert!(matches!(
            known(2).unwrap().compose(known(4).unwrap()),
            Err(BuildError::ChannelMismatch)
        ));

        let wide = Network::identity(&(0..21).collect::<Vec<_>>(), Promise::Increasing).unwrap();
        assert!(matches!(
            wide.shrink(),
            Err(BuildError::TooWide {
                channels: 21,
                limit: 20
            })
        ));
    }

    #[test]
    fn shift_moves_the_block() {
        let moved = known(2).unwrap().shift(5);
        assert_eq!(moved.channels(), &[5, 6]);
        assert_eq!(moved.layers()[0].pairs(), &[Pair { small: 5, large: 6 }]);
    }

    fn assert_top_k(net: &Network, n: usize, k: usize, input: &[u32]) {
        let mut values = input.to_vec();
        assert_eq!(values.len(), n);
        net.sort_u32(&mut values);
        let mut expect = input.to_vec();
        expect.sort_unstable();
        let top: Vec<_> = expect.into_iter().rev().take(k).collect();
        let mut top = top;
        top.sort_unstable();
        assert_eq!(
            &values[n - k..],
            top.as_slice(),
            "n={n} k={k} input={input:?} full_out={values:?}"
        );
    }

    #[test]
    fn top_k_network_fewer_comparators_than_full_sort() {
        let full = generate(8);
        let top3 = generate_top_k(8, 3);
        assert!(top3.comparator_count() < full.comparator_count());
        // Brackets: 7+6+5 = 18; full sort is 19. (Stored 8-comp table was wrong on 0-1.)
        assert_eq!(top3.comparator_count(), 18);
        assert_eq!(full.comparator_count(), 19);
    }

    #[test]
    fn top_k_network_places_k_largest_on_high_channels() {
        let net = generate_top_k(8, 3);
        let input = [37u32, 12, 51, 8, 23, 4, 19, 31];
        assert_top_k(&net, 8, 3, &input);
        assert_top_k(&generate(8), 8, 8, &input);
    }

    #[test]
    fn single_elimination_uses_n_minus_one_comparators() {
        for n in 1..=16 {
            let net = single_elimination(n);
            assert_eq!(net.comparator_count(), n.saturating_sub(1), "n={n}");
            assert_eq!(net.channels(), &(0..n).collect::<Vec<_>>());
        }
    }

    #[test]
    fn top_k_brackets_match_peel_cost() {
        // k·n − k(k+1)/2
        assert_eq!(top_k_by_brackets(8, 1).comparator_count(), 7);
        assert_eq!(top_k_by_brackets(8, 2).comparator_count(), 7 + 6);
        assert_eq!(top_k_by_brackets(8, 3).comparator_count(), 7 + 6 + 5);
        assert_eq!(generate_top_k(8, 1).comparator_count(), 7);
        assert_eq!(generate_top_k(8, 2).comparator_count(), 13);
        assert_eq!(generate_top_k(8, 3).comparator_count(), 18);
        // Large k: brackets lose to full sort.
        assert_eq!(generate_top_k(8, 7).comparator_count(), generate(8).comparator_count());
    }

    #[test]
    fn generate_top_k_selects_every_zero_one_input_through_10() {
        for n in 1..=10 {
            for k in 1..=n {
                let net = generate_top_k(n, k);
                assert!(
                    net.comparator_count() <= generate(n).comparator_count(),
                    "n={n} k={k}: selection should not exceed a full sort"
                );
                for mask in 0..(1u32 << n) {
                    let input: Vec<u32> = (0..n).map(|i| (mask >> i) & 1).collect();
                    assert_top_k(&net, n, k, &input);
                }
            }
        }
    }
}
