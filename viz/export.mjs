// Turns a `--trace` file into pictures:
//
//   node viz/export.mjs trace.json OUTDIR [--title "fib(6)"] [--rounds 0,3,7] [--scale 100]
//
// writes to OUTDIR
//   round-000.svg, …   one per round (or only the ones `--rounds` lists)
//   profile.svg        how many interactions fire in each round (`--scale` fixes the axis's top)
//   viewer.html        every round in one self-contained page, with ← and → to step
//
// Make a trace with `cargo run -p host -- --trace trace.json program.wf`.

import { readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { renderRound, renderProfile } from "./render.mjs";

const args = process.argv.slice(2);
const flag = (name) => {
  const i = args.indexOf(name);
  if (i < 0) return undefined;
  const v = args[i + 1];
  args.splice(i, 2);
  return v;
};
const title = flag("--title") ?? "";
const only = flag("--rounds");
const scale = flag("--scale");
if (args.length !== 2) {
  console.error('usage: node viz/export.mjs trace.json OUTDIR [--title "name"] [--rounds 0,3,7] [--scale 100]');
  process.exit(1);
}
const [input, outdir] = args;
const trace = JSON.parse(readFileSync(input, "utf8"));
if (trace.format !== "weft-trace" || trace.version !== 1) {
  console.error(`${input}: not a version 1 weft trace`);
  process.exit(1);
}
mkdirSync(outdir, { recursive: true });

const last = trace.rounds.length - 1;
// What a round's caption says: what fires, and how many nodes are alive.
const caption = (i) => {
  const r = trace.rounds[i];
  const fire = r.wires.filter((w) => w.rule).length;
  const what =
    i === last ? `done: the result is ${trace.result}`
    : fire === 1 ? "1 interaction fires"
    : `${fire} interactions fire at once`;
  const nodes = r.live - 1;
  return `round ${i} of ${last} · ${what} · ${nodes} node${nodes === 1 ? "" : "s"}`;
};

const picks = only ? only.split(",").map(Number) : trace.rounds.map((_, i) => i);
for (const i of picks) {
  if (!(i >= 0 && i <= last)) {
    console.error(`--rounds: no round ${i}; the trace has 0 to ${last}`);
    process.exit(1);
  }
  const svg = renderRound(trace.rounds[i], { title, subtitle: caption(i) });
  writeFileSync(join(outdir, `round-${String(i).padStart(3, "0")}.svg`), svg);
}
writeFileSync(join(outdir, "profile.svg"), renderProfile(trace, { title: title ? `${title}: parallelism` : "parallelism", scale: scale && Number(scale) }));

// The viewer inlines the renderer, so the page works from a file:// URL, where browsers refuse
// to load modules from the disk.
const here = dirname(fileURLToPath(import.meta.url));
const renderer = readFileSync(join(here, "render.mjs"), "utf8").replace(/^export /gm, "");
const captions = trace.rounds.map((_, i) => caption(i));
const page = `<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>${title || "Weft trace"}</title>
<style>
  :root { color-scheme: light dark; }
  body { margin: 0; font: 14px -apple-system, system-ui, sans-serif; background: Canvas; color: CanvasText; }
  header { position: sticky; top: 0; display: flex; gap: 12px; align-items: center; padding: 10px 16px; background: Canvas; border-bottom: 1px solid #8884; }
  input[type=range] { flex: 1; }
  main { overflow: auto; padding: 8px 16px; }
</style></head>
<body>
<header><button id="prev">←</button><input id="pick" type="range" min="0" max="${last}" value="0"><button id="next">→</button><span id="n"></span></header>
<main id="view"></main>
<script>
${renderer}
const trace = ${JSON.stringify(trace)};
const captions = ${JSON.stringify(captions)};
const title = ${JSON.stringify(title)};
let i = 0;
const show = () => {
  document.getElementById("view").innerHTML = renderRound(trace.rounds[i], { title, subtitle: captions[i] });
  document.getElementById("pick").value = i;
  document.getElementById("n").textContent = i + " / " + ${last};
};
const go = (d) => { i = Math.min(${last}, Math.max(0, i + d)); show(); };
document.getElementById("prev").onclick = () => go(-1);
document.getElementById("next").onclick = () => go(1);
document.getElementById("pick").oninput = (e) => { i = Number(e.target.value); show(); };
addEventListener("keydown", (e) => { if (e.key === "ArrowLeft") go(-1); if (e.key === "ArrowRight") go(1); });
show();
</script>
</body></html>
`;
writeFileSync(join(outdir, "viewer.html"), page);
console.log(`${picks.length} rounds, profile.svg and viewer.html written to ${outdir}`);
