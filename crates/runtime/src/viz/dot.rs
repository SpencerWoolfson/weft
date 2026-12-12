//! Graphviz DOT dump of a single-threaded net (static export).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::net::{Addr, Operations, Port, Side, Slot, Tag, ope_code, ope_stage};
use crate::singlethread::{Heap, Net};

use super::graph::port_label;

/// Graphviz DOT for `net`, starting at the root probe `root`.
///
/// `highlight` is the redex about to fire (drawn in red).
/// `names` maps def ids to `@name` labels when present.
pub fn to_dot<H: Heap>(
    net: &Net<H>,
    root: Slot,
    highlight: Option<(Port, Port)>,
    names: Option<&[String]>,
) -> String {
    let mut tags: BTreeMap<u32, (Tag, u32)> = BTreeMap::new();
    let mut nodes: BTreeSet<u32> = BTreeSet::new();
    let mut leaves: BTreeMap<u64, Port> = BTreeMap::new();
    let mut edges: BTreeSet<(End, End)> = BTreeSet::new();
    let mut queue: VecDeque<Port> = VecDeque::new();

    let remember = |p: Port, tags: &mut BTreeMap<u32, (Tag, u32)>| {
        if p.is_node() {
            tags.insert(p.addr().0, (p.tag(), p.ext()));
        }
    };

    let root_port = net.heap.get(root);
    remember(root_port, &mut tags);
    link_edge(&mut edges, End::Root, endpoint(root_port, &mut leaves));
    enqueue_port(&mut queue, root_port);

    for &(a, b) in net.redexes.shrink.iter().chain(net.redexes.grow.iter()) {
        remember(a, &mut tags);
        remember(b, &mut tags);
        enqueue_port(&mut queue, a);
        enqueue_port(&mut queue, b);
        link_edge(
            &mut edges,
            endpoint(a, &mut leaves),
            endpoint(b, &mut leaves),
        );
    }

    while let Some(p) = queue.pop_front() {
        if !p.is_node() {
            continue;
        }
        let addr = p.addr().0;
        tags.insert(addr, (p.tag(), p.ext()));
        if !nodes.insert(addr) {
            continue;
        }
        for side in [Side::L, Side::R] {
            let q = net.heap.get(Slot::new(Addr(addr), side));
            remember(q, &mut tags);
            let here = End::Aux(addr, side);
            match q.tag() {
                Tag::Var => {
                    let other_slot = q.slot();
                    let other = net.heap.get(other_slot);
                    remember(other, &mut tags);
                    let there = slot_end(other_slot, other, &mut leaves);
                    link_edge(&mut edges, here, there);
                    if other.is_node() {
                        queue.push_back(other);
                    }
                }
                _ => {
                    link_edge(&mut edges, here, endpoint(q, &mut leaves));
                    enqueue_port(&mut queue, q);
                }
            }
        }
    }

    let mut out = String::from("digraph net {\n");
    out.push_str("  graph [rankdir=LR];\n");
    out.push_str("  node [fontname=\"Helvetica\"];\n");
    out.push_str("  edge [dir=none];\n");
    out.push_str("  root [label=\"ROOT\", shape=plaintext];\n");

    for &addr in &nodes {
        let (tag, ext) = tags.get(&addr).copied().unwrap_or((Tag::Comb, 0));
        let label = escape_dot(format_node(tag, ext));
        out.push_str(&format!(
            "  n{addr} [shape=record, label=\"{{{{<p>{label}}}|{{<l>L|<r>R}}}}\"];\n"
        ));
    }

    for (&id, &p) in &leaves {
        out.push_str(&format!(
            "  leaf{id} [shape=box, label=\"{}\"];\n",
            escape_dot(port_label(p, names))
        ));
    }

    for &(a, b) in &edges {
        out.push_str(&format!("  {} -> {};\n", end_dot(a), end_dot(b)));
    }

    if let Some((a, b)) = highlight {
        remember(a, &mut tags);
        remember(b, &mut tags);
        let ea = endpoint(a, &mut leaves);
        let eb = endpoint(b, &mut leaves);
        out.push_str(&format!(
            "  {} -> {} [color=red, penwidth=3, style=dashed, dir=both];\n",
            end_dot(ea),
            end_dot(eb)
        ));
        for p in [a, b] {
            if p.is_node() {
                out.push_str(&format!(
                    "  n{} [style=filled, fillcolor=\"#ffcccc\"];\n",
                    p.addr().0
                ));
            } else if matches!(p.tag(), Tag::Val | Tag::Ref | Tag::Era) {
                leaves.insert(p.0, p);
                out.push_str(&format!(
                    "  leaf{} [style=filled, fillcolor=\"#ffcccc\"];\n",
                    p.0
                ));
            }
        }
    }

    out.push_str("}\n");
    out
}

#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum End {
    Root,
    Aux(u32, Side),
    Principal(u32),
    Leaf(u64),
}

fn link_edge(edges: &mut BTreeSet<(End, End)>, a: End, b: End) {
    if a != b {
        edges.insert(if a <= b { (a, b) } else { (b, a) });
    }
}

fn endpoint(p: Port, leaves: &mut BTreeMap<u64, Port>) -> End {
    match p.tag() {
        Tag::Comb | Tag::Ope | Tag::Swi => End::Principal(p.addr().0),
        Tag::Var => End::Leaf(p.0),
        Tag::Val | Tag::Ref | Tag::Era => {
            leaves.insert(p.0, p);
            End::Leaf(p.0)
        }
    }
}

fn slot_end(slot: Slot, content: Port, leaves: &mut BTreeMap<u64, Port>) -> End {
    match content.tag() {
        Tag::Var => {
            let s = slot.0;
            let addr = (s / 2) as u32;
            let side = if s.is_multiple_of(2) {
                Side::L
            } else {
                Side::R
            };
            End::Aux(addr, side)
        }
        Tag::Comb | Tag::Ope | Tag::Swi => End::Principal(content.addr().0),
        Tag::Val | Tag::Ref | Tag::Era => {
            leaves.insert(content.0, content);
            End::Leaf(content.0)
        }
    }
}

fn enqueue_port(queue: &mut VecDeque<Port>, p: Port) {
    if p.is_node() {
        queue.push_back(p);
    }
}

fn end_dot(e: End) -> String {
    match e {
        End::Root => "root".into(),
        End::Aux(a, Side::L) => format!("n{a}:l"),
        End::Aux(a, Side::R) => format!("n{a}:r"),
        End::Principal(a) => format!("n{a}:p"),
        End::Leaf(id) => format!("leaf{id}"),
    }
}

fn format_node(tag: Tag, ext: u32) -> String {
    match tag {
        Tag::Comb if crate::net::label(ext) == 0 => "CON".into(),
        Tag::Comb => format!("DUP@{}", crate::net::label(ext)),
        Tag::Ope => {
            let code = ope_code(ext);
            let op = Operations::from_code(code);
            let sign = if Operations::is_signed(code) { "-" } else { "" };
            format!("$({sign}{op:?})'{}", ope_stage(ext))
        }
        Tag::Swi => "SWI".into(),
        other => format!("{other:?}"),
    }
}

fn escape_dot(s: String) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::singlethread::{boot, peek_redex};
    use crate::syntax::load_str;

    #[test]
    fn to_dot_smoke() {
        let src = "
@main = out
  & #1u ~ $(.AD  #2u out)
";
        let program = load_str(src).unwrap();
        let (net, root) = boot(&program.book, program.id("main").unwrap());
        let next = peek_redex(&net);
        let dot = to_dot(&net, root, next, Some(&program.names));
        assert!(dot.contains("ROOT"), "{dot}");
        assert!(dot.contains("digraph"), "{dot}");
    }
}
