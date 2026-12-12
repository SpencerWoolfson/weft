# Contributing to Weft

This page is for people changing the compiler or runtime. To write programs in Weft, start with the [README](README.md) and the [language reference](docs/reference.md).

Weft has three parts: an elaborator (a type checker with quantities, vectors, implicit lengths and specialization), a compiler to interaction nets, and two runtimes, one single-threaded and one multithreaded.

## Build

From the repository root (a Cargo workspace):

```bash
cargo build
cargo test
cargo clippy --all-targets
cargo run --release -p runtime -- crates/runtime/programs/fib.ic
cargo run -p host -- run programs/gcd.wf
```

## Layout

The compiler and runtime live in `crates/`, one crate per pipeline stage, in the order a program flows through them:

| Stage | Crates | What it does |
|---|---|---|
| Read | `sexp`, `surface`, `sugar` | `.wf` and `.sexpr` source to the main-language tree |
| Desugar | `desugar`, `sortnet` | main language to core S-expressions; `sort` to sorting networks |
| Check | `lang`, `elaborator` | types, quantities and lengths; one copy per length |
| Compile | `compiler` | core to an interaction net |
| Run | `net`, `runtime`, `host` | the net format, both runtimes, the `weft` command |

Everything else sits at the top level:

- `programs/`: example programs, in both the `.wf` syntax and the S-expression core. The compiler's tests run them.
- `docs/`: documentation for people writing programs. `docs/brand/` has the logo.
- `bench/`: benchmark scripts and raw results.
- `viz/`: draws `weft trace` output as pictures. `editors/`: highlighting for `.wf` and `.ic` in VS Code and Cursor.

## Rules worth knowing

- **The single-threaded runtime is the reference.** The multithreaded one must agree with it, in answer and in number of interactions, and the tests check this program by program.
- **Interaction rules are written once**, in the `net` crate, and both runtimes use them.
- **Every rule frees the nodes it consumes.** A test checks that nothing leaks on either runtime.

Comments in the code sometimes cite design notes such as `runtime-notes.md` or `work/…`. Those notes are kept in the development repository and aren't published here.

## Reporting a bug

Open an issue with the program, the command you ran, and what it printed. A program that's as small as you can make it helps most.
