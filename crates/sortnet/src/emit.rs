//! Bitonic sorting networks built from `.MN` and `.MX`.
//!
//! Each comparator reads two channels and writes the smaller on one and the larger on the other.
//! `up` chooses which channel receives the smaller value. Signedness is the op's own bit:
//! `$(.MN a b)` compares the bits as unsigned, and `$(-.MN a b)` compares them as signed.
//! The values stay whatever kind they were written as.

/// One comparator. Channels `i` and `j` are positions in the list.
/// When `up` is set, channel `i` receives the smaller value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Comparator {
    pub i: usize,
    pub j: usize,
    pub up: bool,
}

/// The bitonic network for `n` channels. `n` is a power of two.
pub fn bitonic(n: usize) -> Vec<Comparator> {
    assert!(
        n.is_power_of_two() && n >= 1,
        "a bitonic network needs a power-of-two length"
    );
    let mut out = Vec::new();
    sort(&mut out, 0, n, true);
    out
}

fn sort(out: &mut Vec<Comparator>, lo: usize, n: usize, up: bool) {
    if n <= 1 {
        return;
    }
    let half = n / 2;
    sort(out, lo, half, true);
    sort(out, lo + half, half, false);
    merge(out, lo, n, up);
}

fn merge(out: &mut Vec<Comparator>, lo: usize, n: usize, up: bool) {
    if n <= 1 {
        return;
    }
    let half = n / 2;
    for i in 0..half {
        out.push(Comparator {
            i: lo + i,
            j: lo + i + half,
            up,
        });
    }
    merge(out, lo, half, up);
    merge(out, lo + half, half, up);
}

/// A closed `@main` that sorts `values`.
///
/// Each entry is a literal already written in the text format, such as `#4u` or `#-3`.
/// `signed` sets the bit on every `.MN` and `.MX`. A channel that a later comparator reads
/// twice is split with a `DUP`, because a variable may appear only twice.
pub fn program(values: &[&str], signed: bool) -> String {
    assert!(
        values.len().is_power_of_two() && values.len() >= 2,
        "sort at least two values"
    );
    let sign = if signed { "-" } else { "" };
    let mut channel: Vec<String> = values.iter().map(|s| (*s).to_string()).collect();
    let mut body = String::new();
    let mut fresh = 0u32;

    for c in bitonic(values.len()) {
        let (a_min, a_max) = split(&channel[c.i], &mut fresh, &mut body);
        let (b_min, b_max) = split(&channel[c.j], &mut fresh, &mut body);
        let small = wire(&mut fresh);
        let large = wire(&mut fresh);
        body.push_str(&format!(
            "{a_min} ~ $({sign}.MN {b_min} {small}) & {a_max} ~ $({sign}.MX {b_max} {large}) & "
        ));
        if c.up {
            channel[c.i] = small;
            channel[c.j] = large;
        } else {
            channel[c.i] = large;
            channel[c.j] = small;
        }
    }

    let root = nest(&channel);
    let body = body.trim_end_matches(" & ");
    format!("@main = {root} & {body}\n")
}

// A literal can be written twice. A wire name is already used once, so a DUP makes the two reads.
fn split(src: &str, fresh: &mut u32, body: &mut String) -> (String, String) {
    if src.starts_with('#') {
        return (src.to_string(), src.to_string());
    }
    let a = wire(fresh);
    let b = wire(fresh);
    body.push_str(&format!("{src} ~ {{{a} {b}}} & "));
    (a, b)
}

fn wire(fresh: &mut u32) -> String {
    let name = format!("w{fresh}");
    *fresh += 1;
    name
}

fn nest(names: &[String]) -> String {
    match names {
        [only] => only.clone(),
        [head, rest @ ..] => format!("({head} {})", nest(rest)),
        [] => String::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sorted_unsigned(values: &[u32], net: &[Comparator]) -> Vec<u32> {
        let mut v = values.to_vec();
        for c in net {
            let (a, b) = (v[c.i], v[c.j]);
            let (lo, hi) = if c.up {
                (a.min(b), a.max(b))
            } else {
                (a.max(b), a.min(b))
            };
            v[c.i] = lo;
            v[c.j] = hi;
        }
        v
    }

    #[test]
    fn eight_channels_sort_every_bit_pattern() {
        let net = bitonic(8);
        assert_eq!(net.len(), 24);
        for bits in 0..256 {
            let input: Vec<u32> = (0..8).map(|i| (bits >> i) & 1).collect();
            let mut expect = input.clone();
            expect.sort();
            assert_eq!(sorted_unsigned(&input, &net), expect);
        }
    }

    #[test]
    fn emitted_text_mentions_min() {
        let up = program(&["#4u", "#1u", "#3u", "#2u"], false);
        assert!(up.contains("$(.MN"), "{up}");
        let signed = program(&["#-1", "#-3", "#2", "#5"], true);
        assert!(signed.contains("$(-.MN"), "{signed}");
    }
}
