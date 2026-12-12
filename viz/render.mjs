// Draws one round of a `--trace` file (crates/runtime/src/trace.rs) as SVG. Pure functions from data to
// a string, with no DOM, so the same code runs under Node for the docs' static diagrams and in the
// browser for the interactive page and the editor's info view (work/docs-and-outreach.md §3, §4,
// decision 5). No dependencies.
//
// Layout. Every agent's principal port has exactly one wire. When its other end is an aux port,
// the agent hangs below that port, so the net is a forest: each tree starts at the result (`root`)
// or at one side of a redex. Trees are laid out with the usual tidy-tree rule (a node centred over
// its children), side by side: the result first, then each redex as its two trees with their tops
// joined by an arc, the interaction about to happen. Wires joining two aux ports are drawn as
// curves below the trees.

export const SIZE = {
  agentH: 30, // triangle height
  agentW: 34, // least triangle width
  level: 64, // vertical distance between a node and its children
  unit: 46, // horizontal room for one leaf
  gap: 30, // between trees
  margin: 24,
  top: 120, // room above the first row for the title and the redex arcs
  rowGap: 90, // between rows, room for the next row's arcs
  maxWidth: 1100, // trees wrap onto a new row past this
  font: 12,
};

// What each rule (net::Rule, in the trace's lowercase spelling) is called on the picture.
const RULES = {
  erase: "erase", eraseleaf: "erase", annihilate: "annihilate", commute: "commute", copy: "copy",
  operate: "compute", branch: "branch", expand: "call", illtyped: "ill-typed",
};

// Short spellings for the net's operations (net::Operations), in the notation a programmer knows.
const OPS = {
  Add: "+", AddChecked: "+", Sub: "−", SubWrap: "−", MulLo: "×", MulHi: "×hi", MulChecked: "×",
  Div: "/", Mod: "%", Lt: "<", Eq: "==", Xor: "^", And: "&", Or: "|", Shl: "<<", Shr: ">>",
  Min: "min", Max: "max", Convert: "conv", ArrayNew: "array", ArrayLen: "len", ArrayGet: "get",
  ArraySet: "set", ArrayPush: "push", ArrayPop: "pop", StringCat: "cat",
};

// What a node shows. `op` labels are `Name` or `Name operand`.
function text(node) {
  switch (node.kind) {
    case "con": return "";
    case "dup": return "dup";
    case "ctor": return "#" + node.label;
    case "op": {
      const [name, operand] = node.label.split(" ");
      const sym = OPS[name] ?? name;
      return operand === undefined ? sym : `${sym} ${operand}`;
    }
    case "switch": return "?";
    case "num": return node.label;
    case "ref": return "@" + node.label;
    case "erase": return "";
    case "root": return "result";
    default: return node.label;
  }
}

const textWidth = (s) => s.length * SIZE.font * 0.62;

const isLeaf = (kind) => kind === "num" || kind === "ref" || kind === "erase";

// Positions for every node in a round, and the wires sorted by how they're drawn.
export function layout(round) {
  const nodes = new Map(round.nodes.map((n) => [n.id, { ...n, text: text(n), kids: {}, parent: null }]));
  const at = new Map(); // "id/port" -> the wire's other end and rule
  for (const w of round.wires) {
    at.set(w.a.join("/"), { id: w.b[0], port: w.b[1], rule: w.rule });
    at.set(w.b.join("/"), { id: w.a[0], port: w.a[1], rule: w.rule });
  }
  const slots = (n) => (n.kind === "root" ? ["p"] : isLeaf(n.kind) ? [] : ["l", "r"]);

  // Tree edges: an aux port (or the result's port) whose wire reaches a principal port.
  const auxWires = [];
  for (const n of nodes.values()) {
    for (const s of slots(n)) {
      const other = at.get(`${n.id}/${s}`);
      if (!other) continue;
      if (other.port === "p" && other.id !== "root") {
        n.kids[s] = other.id;
        nodes.get(other.id).parent = n.id;
      } else if (`${n.id}/${s}` < `${other.id}/${other.port}`) {
        auxWires.push([[n.id, s], [other.id, other.port]]);
      }
    }
  }

  // Groups of trees, in drawing order: the result; each redex, its two sides together; then
  // anything left (a loop of nodes that reaches neither, which a finished program doesn't build).
  // Redexes between two leaves, such as an eraser meeting a number, go last: they are real work
  // but say little.
  const redexes = round.wires.filter((w) => w.rule);
  const leafOnly = (w) => isLeaf(nodes.get(w.a[0]).kind) && isLeaf(nodes.get(w.b[0]).kind);
  const groups = [["root"]];
  for (const w of redexes.filter((w) => !leafOnly(w))) groups.push([w.a[0], w.b[0]]);
  for (const w of redexes.filter(leafOnly)) groups.push([w.a[0], w.b[0]]);
  const placed = new Set(groups.flat());
  for (const n of nodes.values()) if (n.parent === null && !placed.has(n.id)) groups.push([n.id]);

  // Width of each subtree, in pixels.
  const width = new Map();
  const own = (n) => isLeaf(n.kind) || n.kind === "root"
    ? Math.max(SIZE.unit, textWidth(n.text) + 18)
    : Math.max(SIZE.agentW, textWidth(n.text) + 22) + 12;
  const measure = (id) => {
    const n = nodes.get(id);
    let sum = 0;
    for (const s of slots(n)) sum += n.kids[s] ? measure(n.kids[s]) : SIZE.unit * 0.6;
    const w = Math.max(own(n), sum);
    width.set(id, w);
    return w;
  };
  const depth = (id) => {
    const n = nodes.get(id);
    return 1 + Math.max(0, ...Object.values(n.kids).map(depth));
  };
  // A node at its subtree's centre, children left to right below it.
  const place = (id, left, level, top) => {
    const n = nodes.get(id);
    n.y = top + level * SIZE.level;
    const kids = slots(n);
    const total = kids.reduce((t, s) => t + (n.kids[s] ? width.get(n.kids[s]) : SIZE.unit * 0.6), 0);
    let x = left + (width.get(id) - total) / 2;
    const centres = [];
    for (const s of kids) {
      const w = n.kids[s] ? width.get(n.kids[s]) : SIZE.unit * 0.6;
      if (n.kids[s]) place(n.kids[s], x, level + 1, top);
      centres.push(x + w / 2);
      x += w;
    }
    n.x = centres.length ? (centres[0] + centres[centres.length - 1]) / 2 : left + width.get(id) / 2;
  };
  // Groups left to right, wrapping onto a new row past `maxWidth`.
  let left = SIZE.margin;
  let top = SIZE.top;
  let rowLevels = 0;
  for (const group of groups) {
    const w = group.reduce((t, id) => t + measure(id), 0) + SIZE.gap * (group.length - 1);
    if (left > SIZE.margin && left + w > SIZE.maxWidth) {
      left = SIZE.margin;
      top += rowLevels * SIZE.level + SIZE.rowGap;
      rowLevels = 0;
    }
    for (const id of group) {
      place(id, left, 0, top);
      left += width.get(id) + SIZE.gap;
      rowLevels = Math.max(rowLevels, depth(id));
    }
    left += SIZE.gap;
  }

  const xs = [...nodes.values()];
  const w = Math.max(...xs.map((n) => n.x)) + SIZE.unit + SIZE.margin;
  const h = Math.max(...xs.map((n) => n.y)) + SIZE.agentH + SIZE.level * 0.9 + SIZE.margin;
  return { nodes, redexes, auxWires, width: Math.max(w, 320), height: h };
}

// Where a port sits on the drawing.
function port(n, p) {
  if (n.kind === "root") return { x: n.x, y: n.y + 14 };
  if (isLeaf(n.kind)) return { x: n.x, y: n.y };
  if (p === "p") return { x: n.x, y: n.y };
  const half = Math.max(SIZE.agentW, textWidth(n.text) + 22) / 2;
  return { x: n.x + (p === "l" ? -half + 7 : half - 7), y: n.y + SIZE.agentH };
}

const esc = (s) => String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");

// Colours as CSS classes, with a dark scheme, so a standalone SVG on GitHub follows the reader's
// theme.
const STYLE = `
  .bg { fill: #ffffff; }
  .wire { stroke: #8a8f98; stroke-width: 1.4; fill: none; }
  .arc { stroke: #e8590c; stroke-width: 2.6; fill: none; }
  .rule { fill: #e8590c; font-weight: 600; }
  .t { font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: ${SIZE.font}px; fill: #1f2328; }
  .title { font-family: -apple-system, system-ui, sans-serif; font-size: 14px; fill: #1f2328; }
  .sub { font-family: -apple-system, system-ui, sans-serif; font-size: 12px; fill: #656d76; }
  .con { fill: #dbeafe; stroke: #2563eb; }
  .dup { fill: #fce7f3; stroke: #db2777; }
  .ctor { fill: #ede9fe; stroke: #7c3aed; }
  .op { fill: #fef3c7; stroke: #d97706; }
  .switch { fill: #dcfce7; stroke: #16a34a; }
  .num { fill: #f6f8fa; stroke: #57606a; }
  .ref { fill: #f6f8fa; stroke: #0969da; }
  .erase { fill: #57606a; }
  .root { fill: #1f2328; }
  .active { stroke-width: 2.6; }
  @media (prefers-color-scheme: dark) {
    .bg { fill: #0d1117; }
    .wire { stroke: #6e7681; }
    .t, .title { fill: #e6edf3; }
    .sub { fill: #8d96a0; }
    .con { fill: #172554; stroke: #60a5fa; }
    .dup { fill: #500724; stroke: #f472b6; }
    .ctor { fill: #2e1065; stroke: #a78bfa; }
    .op { fill: #451a03; stroke: #fbbf24; }
    .switch { fill: #052e16; stroke: #4ade80; }
    .num, .ref { fill: #161b22; stroke: #8d96a0; }
    .erase { fill: #8d96a0; }
    .root { fill: #e6edf3; }
  }`;

// One round as a standalone SVG. `title` and `subtitle` are drawn at the top left.
export function renderRound(round, { title = "", subtitle = "" } = {}) {
  const L = layout(round);
  const active = new Set(L.redexes.flatMap((w) => [w.a[0], w.b[0]]));
  const out = [];
  out.push(`<svg xmlns="http://www.w3.org/2000/svg" width="${Math.ceil(L.width)}" height="${Math.ceil(L.height)}" viewBox="0 0 ${Math.ceil(L.width)} ${Math.ceil(L.height)}">`);
  out.push(`<style>${STYLE}</style>`);
  out.push(`<rect class="bg" width="100%" height="100%"/>`);
  if (title) out.push(`<text class="title" x="${SIZE.margin}" y="22">${esc(title)}</text>`);
  if (subtitle) out.push(`<text class="sub" x="${SIZE.margin}" y="40">${esc(subtitle)}</text>`);

  // Tree edges, then aux-to-aux curves, below the nodes.
  for (const n of L.nodes.values()) {
    for (const [s, kid] of Object.entries(n.kids)) {
      const a = port(n, s);
      const b = L.nodes.get(kid);
      out.push(`<line class="wire" x1="${a.x}" y1="${a.y}" x2="${b.x}" y2="${b.y}"/>`);
    }
  }
  for (const [[ia, pa], [ib, pb]] of L.auxWires) {
    const a = port(L.nodes.get(ia), pa);
    const b = port(L.nodes.get(ib), pb);
    const dip = 34 + Math.min(80, Math.abs(a.x - b.x) / 6);
    out.push(`<path class="wire" d="M${a.x},${a.y} C${a.x},${a.y + dip} ${b.x},${b.y + dip} ${b.x},${b.y}"/>`);
  }
  // Redexes: an arc over the two tops, named by its rule.
  for (const w of L.redexes) {
    const a = L.nodes.get(w.a[0]);
    const b = L.nodes.get(w.b[0]);
    const mid = (a.x + b.x) / 2;
    const lift = 26 + Math.min(30, Math.abs(a.x - b.x) / 8);
    out.push(`<path class="arc" d="M${a.x},${a.y} C${a.x},${a.y - lift} ${b.x},${b.y - lift} ${b.x},${b.y}"/>`);
    out.push(`<text class="t rule" x="${mid}" y="${Math.min(a.y, b.y) - lift + 2}" text-anchor="middle">${esc(RULES[w.rule] ?? w.rule)}</text>`);
  }

  for (const n of L.nodes.values()) {
    const cls = n.kind + (active.has(n.id) ? " active" : "");
    if (n.kind === "root") {
      out.push(`<text class="t" x="${n.x}" y="${n.y + 2}" text-anchor="middle">result</text>`);
      out.push(`<circle class="root" cx="${n.x}" cy="${n.y + 14}" r="3"/>`);
    } else if (n.kind === "erase") {
      out.push(`<circle class="${cls}" cx="${n.x}" cy="${n.y + 6}" r="6"/>`);
    } else if (isLeaf(n.kind)) {
      const w = Math.max(26, textWidth(n.text) + 14);
      out.push(`<rect class="${cls}" x="${n.x - w / 2}" y="${n.y}" width="${w}" height="20" rx="10"/>`);
      out.push(`<text class="t" x="${n.x}" y="${n.y + 14}" text-anchor="middle">${esc(n.text)}</text>`);
    } else {
      const half = Math.max(SIZE.agentW, textWidth(n.text) + 22) / 2;
      const y0 = n.y, y1 = n.y + SIZE.agentH;
      out.push(`<path class="${cls}" d="M${n.x},${y0} L${n.x + half},${y1} L${n.x - half},${y1} Z"/>`);
      if (n.text) out.push(`<text class="t" x="${n.x}" y="${y1 - 7}" text-anchor="middle">${esc(n.text)}</text>`);
    }
  }
  out.push(`</svg>`);
  return out.join("\n");
}

// How many interactions each round fires, as a bar chart: the program's parallelism over time.
// `scale` fixes the top of the axis, so profiles of different programs can be compared.
export function renderProfile(trace, { title = "", scale } = {}) {
  const widths = trace.rounds.map((r) => r.wires.filter((w) => w.rule).length);
  const n = widths.length;
  const most = Math.max(1, ...widths);
  const max = Math.max(most, scale ?? 0);
  const plotW = Math.min(900, Math.max(320, n * 8));
  const plotH = 160;
  const left = 44, top = title ? 54 : 20, bottom = 36;
  const W = left + plotW + SIZE.margin, H = top + plotH + bottom;
  const bar = plotW / n;
  const out = [];
  out.push(`<svg xmlns="http://www.w3.org/2000/svg" width="${W}" height="${H}" viewBox="0 0 ${W} ${H}">`);
  out.push(`<style>${STYLE} .bar { fill: #2563eb; } @media (prefers-color-scheme: dark) { .bar { fill: #60a5fa; } }</style>`);
  out.push(`<rect class="bg" width="100%" height="100%"/>`);
  if (title) {
    out.push(`<text class="title" x="${SIZE.margin}" y="22">${esc(title)}</text>`);
    const total = widths.reduce((a, b) => a + b, 0);
    out.push(`<text class="sub" x="${SIZE.margin}" y="40">${total} interactions in ${n - 1} rounds: ${(total / Math.max(1, n - 1)).toFixed(1)} at once on average, ${most} at most</text>`);
  }
  widths.forEach((v, i) => {
    const h = (v / max) * plotH;
    out.push(`<rect class="bar" x="${left + i * bar + 0.5}" y="${top + plotH - h}" width="${Math.max(1, bar - 1)}" height="${h}"/>`);
  });
  out.push(`<line class="wire" x1="${left}" y1="${top + plotH}" x2="${left + plotW}" y2="${top + plotH}"/>`);
  out.push(`<text class="sub" x="${left - 6}" y="${top + 10}" text-anchor="end">${max}</text>`);
  out.push(`<text class="sub" x="${left - 6}" y="${top + plotH}" text-anchor="end">0</text>`);
  out.push(`<text class="sub" x="${left + plotW / 2}" y="${H - 10}" text-anchor="middle">round</text>`);
  out.push(`</svg>`);
  return out.join("\n");
}
