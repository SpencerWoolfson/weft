//! Snapshot of a net for terminal / TUI drawing: shapes, colors, layout, active edges.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use ratatui::style::Color;

use crate::net::{Addr, Kind, Operations, Port, Rule, Side, Slot, Tag, ope_code, ope_stage};
use crate::singlethread::{Heap, Net};

#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum NodeId {
    Root,
    Agent(u32),
    Leaf(u64),
}

#[derive(Clone, Debug)]
pub struct NodeView {
    pub id: NodeId,
    pub label: String,
    pub glyph: char,
    pub color: Color,
    pub depth: u16,
    #[allow(dead_code)] // kept for a future spatial layout
    pub row: u16,
}

#[derive(Clone, Debug)]
pub struct ActiveEdge {
    pub index: usize,
    pub a: NodeId,
    pub b: NodeId,
    pub label: String,
    pub rule: Rule,
}

#[derive(Clone, Debug)]
pub struct GraphView {
    pub nodes: Vec<NodeView>,
    #[allow(dead_code)] // full wiring; UI shows meetings + depth chips for now
    pub wires: Vec<(NodeId, NodeId)>,
    pub actives: Vec<ActiveEdge>,
    pub live: usize,
    pub root_text: String,
}

pub fn snapshot<H: Heap>(
    net: &Net<H>,
    root: Slot,
    names: Option<&[String]>,
    root_text: String,
) -> GraphView {
    let mut tags: BTreeMap<u32, (Tag, u32)> = BTreeMap::new();
    let mut depth_of: BTreeMap<NodeId, u16> = BTreeMap::new();
    let mut leaves: BTreeMap<u64, Port> = BTreeMap::new();
    let mut wires: BTreeSet<(NodeId, NodeId)> = BTreeSet::new();
    let mut queue: VecDeque<(NodeId, u16)> = VecDeque::new();

    let remember = |p: Port, tags: &mut BTreeMap<u32, (Tag, u32)>| {
        if p.is_node() {
            tags.insert(p.addr().0, (p.tag(), p.ext()));
        }
    };

    depth_of.insert(NodeId::Root, 0);
    queue.push_back((NodeId::Root, 0));

    let root_port = net.heap.get(root);
    remember(root_port, &mut tags);
    let rid = port_id(root_port, &mut leaves);
    link(&mut wires, NodeId::Root, rid);
    if let std::collections::btree_map::Entry::Vacant(e) = depth_of.entry(rid) {
        e.insert(1);
        queue.push_back((rid, 1));
    }

    for &(a, b) in net.redexes.shrink.iter().chain(net.redexes.grow.iter()) {
        remember(a, &mut tags);
        remember(b, &mut tags);
        let _ = port_id(a, &mut leaves);
        let _ = port_id(b, &mut leaves);
    }

    while let Some((id, depth)) = queue.pop_front() {
        let NodeId::Agent(addr) = id else {
            continue;
        };
        let Some(&(tag, ext)) = tags.get(&addr) else {
            continue;
        };
        let _ = (tag, ext);
        for side in [Side::L, Side::R] {
            let q = net.heap.get(Slot::new(Addr(addr), side));
            remember(q, &mut tags);
            let other = match q.tag() {
                Tag::Var => {
                    let slot = q.slot();
                    let content = net.heap.get(slot);
                    remember(content, &mut tags);
                    match content.tag() {
                        Tag::Var => NodeId::Agent((slot.0 / 2) as u32),
                        _ => port_id(content, &mut leaves),
                    }
                }
                _ => port_id(q, &mut leaves),
            };
            link(&mut wires, NodeId::Agent(addr), other);
            if let std::collections::btree_map::Entry::Vacant(e) = depth_of.entry(other) {
                e.insert(depth + 1);
                queue.push_back((other, depth + 1));
            }
        }
    }

    let mut rows_at: BTreeMap<u16, u16> = BTreeMap::new();
    let mut nodes = Vec::new();
    let mut ids: Vec<NodeId> = depth_of.keys().copied().collect();
    ids.sort_by_key(|id| (depth_of[id], *id));

    for id in ids {
        let depth = depth_of[&id];
        let row = {
            let e = rows_at.entry(depth).or_insert(0);
            let r = *e;
            *e += 1;
            r
        };
        let (glyph, color, label) = style_of(id, &tags, &leaves, names);
        nodes.push(NodeView {
            id,
            label,
            glyph,
            color,
            depth,
            row,
        });
    }

    let mut actives = Vec::new();
    for (index, (a, b)) in net.redexes.ordered().into_iter().enumerate() {
        remember(a, &mut tags);
        remember(b, &mut tags);
        let aid = port_id(a, &mut leaves);
        let bid = port_id(b, &mut leaves);
        for (id, p) in [(aid, a), (bid, b)] {
            if nodes.iter().any(|n| n.id == id) {
                continue;
            }
            let depth = *depth_of.get(&id).unwrap_or(&0);
            let row = {
                let e = rows_at.entry(depth).or_insert(0);
                let r = *e;
                *e += 1;
                r
            };
            if let NodeId::Agent(addr) = id {
                tags.insert(addr, (p.tag(), p.ext()));
            }
            let (glyph, color, label) = style_of(id, &tags, &leaves, names);
            nodes.push(NodeView {
                id,
                label,
                glyph,
                color,
                depth,
                row,
            });
        }
        actives.push(ActiveEdge {
            index,
            a: aid,
            b: bid,
            label: format!("{} ~ {}", port_label(a, names), port_label(b, names)),
            rule: Rule::of(a, b),
        });
    }

    GraphView {
        nodes,
        wires: wires.into_iter().collect(),
        actives,
        live: net.heap.live(),
        root_text,
    }
}

fn style_of(
    id: NodeId,
    tags: &BTreeMap<u32, (Tag, u32)>,
    leaves: &BTreeMap<u64, Port>,
    names: Option<&[String]>,
) -> (char, Color, String) {
    match id {
        NodeId::Root => ('○', Color::White, "ROOT".into()),
        NodeId::Agent(addr) => {
            let (tag, ext) = tags.get(&addr).copied().unwrap_or((Tag::Comb, 0));
            agent_style(tag, ext)
        }
        NodeId::Leaf(bits) => {
            let p = leaves.get(&bits).copied().unwrap_or(Port(bits));
            leaf_style(p, names)
        }
    }
}

fn link(wires: &mut BTreeSet<(NodeId, NodeId)>, a: NodeId, b: NodeId) {
    if a != b {
        wires.insert(if a <= b { (a, b) } else { (b, a) });
    }
}

fn port_id(p: Port, leaves: &mut BTreeMap<u64, Port>) -> NodeId {
    match p.tag() {
        Tag::Comb | Tag::Ope | Tag::Swi => NodeId::Agent(p.addr().0),
        Tag::Val | Tag::Ref | Tag::Era | Tag::Var => {
            leaves.insert(p.0, p);
            NodeId::Leaf(p.0)
        }
    }
}

fn agent_style(tag: Tag, ext: u32) -> (char, Color, String) {
    match tag {
        Tag::Comb if crate::net::label(ext) == 0 => ('◇', Color::Cyan, "CON".into()),
        Tag::Comb => ('◆', Color::Magenta, format!("DUP{}", crate::net::label(ext))),
        Tag::Ope => {
            let code = ope_code(ext);
            let op = Operations::from_code(code);
            let sign = if Operations::is_signed(code) { "-" } else { "" };
            (
                '⊕',
                Color::Yellow,
                format!("{sign}{op:?}'{}", ope_stage(ext)),
            )
        }
        Tag::Swi => ('?', Color::Blue, "SWI".into()),
        other => ('·', Color::Gray, format!("{other:?}")),
    }
}

fn leaf_style(p: Port, names: Option<&[String]>) -> (char, Color, String) {
    match p.tag() {
        Tag::Era => ('∅', Color::DarkGray, "*".into()),
        Tag::Ref => (
            '@',
            Color::White,
            match names.and_then(|n| n.get(p.payload() as usize)) {
                Some(name) => format!("@{name}"),
                None => format!("@{}", p.payload()),
            },
        ),
        Tag::Val => {
            let v = p.value();
            let label = match v.kind {
                Kind::I32 => format!("#{}", v.bits as i32),
                Kind::U32 => format!("#{}u", v.bits),
                Kind::Bool => {
                    if v.bits != 0 {
                        "#true".into()
                    } else {
                        "#false".into()
                    }
                }
                Kind::Handle => format!("#h{}", v.bits),
                Kind::String => format!("#s{}", v.bits),
            };
            ('▪', Color::Green, label)
        }
        _ => ('·', Color::Gray, format!("{p:?}")),
    }
}

pub fn port_label(p: Port, names: Option<&[String]>) -> String {
    match p.tag() {
        Tag::Era => "*".into(),
        Tag::Ref => leaf_style(p, names).2,
        Tag::Val => leaf_style(p, names).2,
        Tag::Comb if crate::net::label(p.ext()) == 0 => format!("◇{}", p.addr().0),
        Tag::Comb => format!("◆{}@{}", crate::net::label(p.ext()), p.addr().0),
        Tag::Ope => {
            let code = ope_code(p.ext());
            let op = Operations::from_code(code);
            let sign = if Operations::is_signed(code) { "-" } else { "" };
            format!("⊕{sign}{op:?}@{}", p.addr().0)
        }
        Tag::Swi => format!("?{}", p.addr().0),
        Tag::Var => format!("VAR{}", p.slot().0),
    }
}
