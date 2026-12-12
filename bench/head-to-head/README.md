# Head-to-head harness

Repeatable comparisons against HVM2, Bend 1, Bend 2 and Bend 2's C twins.
Proposal: [`proposals/head-to-head.md`](../../proposals/head-to-head.md).
Plan: [`plans/head-to-head.md`](../../plans/head-to-head.md).

**Outside the Cargo workspace.** Do not add this tree as a workspace member or to CI.

## Headline metric

Wall time per checked answer. Interactions / IPS / WPI (and HVM2 `ITRS` / `MIPS`) are diagnostics only — counts are not comparable across systems without the caveats in the proposal (§6 item 7).

## Layout

```
bench/head-to-head/
  README.md          this file (install pins)
  run.sh             driver: one program → CSV rows
  results/           dated CSVs (machine + commits in the header)
  fib/               A1 stubs (Phase 0)
    main.ic          → symlink / copy of our fib (see below)
    NOTES.md         sizes, expected answers, algorithm notes
```

Later phases add `sum-seq/`, `sum-par/`, … and Group C ports under the same pattern.

## Install pins (Spencer runs these)

Record the commit / version that actually builds on the base M3 in `results/` and here when known.

| System | Upstream | Install notes |
|--------|----------|---------------|
| **Ours** | this repo | `cargo build --release -p runtime` |
| **HVM2** | [`HigherOrderCO/HVM2`](https://github.com/HigherOrderCO/HVM2) | On this machine: `hvm` 2.0.22 via `cargo install` (`~/.cargo/bin/hvm`). Prefer `hvm run-c` / `hvm gen-c` for release timings. Thread count for C is a build-time constant (`TPC_L2`). |
| **Bend 1** | [`HigherOrderCO/Bend1`](https://github.com/HigherOrderCO/Bend1) | **Not installed yet** (2026-11-15). Homebrew `bend` is Bend 2. Pin a Bend 1 checkout when adding Group B. |
| **Bend 2** | [`bendlang/bend`](https://github.com/bendlang/bend) | On this machine: Homebrew `bend` 2.0.40 (`/opt/homebrew/bin/bend`). Prefer `bend file.bend -o bin` then time the binary (compile excluded). |

Phase 0 records which of these build on this machine; gaps are findings, not blockers for systems that do build.

## CSV format

`results/<YYYY-MM-DD>-<machine>.csv` columns:

```
date,machine,program,system,mode,threads,n,answer,wall_s,interactions,ips_or_mips,wpi,peak_rss_bytes,repo_commit,tool_commit,notes
```

Empty fields are allowed when a system does not report them. Put interaction-count caveats in `notes`.

## Programs

| Dir | ID | NOTES |
|-----|----|-------|
| [`fib/`](fib/) | A1 | [`fib/NOTES.md`](fib/NOTES.md) |
| [`sum-seq/`](sum-seq/) | A2 | [`sum-seq/NOTES.md`](sum-seq/NOTES.md) |
| [`sum-par/`](sum-par/) | A3 | [`sum-par/NOTES.md`](sum-par/NOTES.md) |
| [`bitonic/`](bitonic/) | A4 | [`bitonic/NOTES.md`](bitonic/NOTES.md) |
| [`tree-fold/`](tree-fold/) | A5 | [`tree-fold/NOTES.md`](tree-fold/NOTES.md) |

Phase 1 table: `runtime-notes.md` §6; CSV `results/2026-11-15-phase1-m3.csv`.

Emit selected `.sexpr` → `.ic` (not sum-seq): `cargo run -p compiler --example emit_h2h`.
