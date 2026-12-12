<p align="center">
  <img src="docs/brand/logo.svg" width="150" alt="The Weft logo: a geometric W in a square plate with crop marks. The W's two bottom points are interaction-net nodes, joined beneath by the wire between their principal ports.">
</p>

<h1 align="center">Weft</h1>

<p align="center">
  <b>Parallel by construction.</b><br>
  Write the plain program, and it runs on every core. A typed language that compiles to interaction nets: no locks, no garbage collector.
</p>

<p align="center">
  <a href="docs/how-weft-runs.md">How Weft runs</a> ·
  <a href="docs/reference.md">Language reference</a> ·
  <a href="programs/">Example programs</a> ·
  <a href="#getting-started">Get started</a>
</p>

---

**This is an ordinary recursive function.** There is no thread, task or `async` in it:

```rust
fn fib(n: Nat) -> Nat {
    match n {
        0 => 0,
        1 => 1,
        k => fib(k - 1) + fib(k - 2),
    }
}
```

**Weft runs it on every core anyway.** The two recursive calls don't depend on each other, so they run at the same time, and so do theirs:

| Program | 1 thread | 8 threads | Speed-up |
|---|--:|--:|--:|
| N-queens, n = 10 | 538 ms | 109 ms | **4.9×** |
| Mandelbrot, 200 × 200 | 147 ms | 31 ms | **4.7×** |
| `fib(30)` | 467 ms | 113 ms | **4.1×** |
| Minimax, depth 20 | 718 ms | 194 ms | **3.7×** |

Same source, same answer, same number of steps; only the core count changed. Base Apple M3 (4 performance and 4 efficiency cores), best of five. The [script and raw numbers](bench/wf-threads/) are in the repository, so you can check them on your own machine.

<p align="center">
  <a href="#getting-started"><b>Run your first program →</b></a>&nbsp;&nbsp;·&nbsp;&nbsp;<a href="docs/how-weft-runs.md">See how it works</a>
</p>

**This is Weft 0.0.0, the first release, and Weft is early.** It runs real programs (search, sorting, Sudoku, a bytecode interpreter), but its syntax, output format and performance will change before a 1.0. [What's in 0.0.0](#whats-in-000) lists what works and what doesn't yet.

## What it does for you

### Your program uses one core

Most code runs on one core and leaves the rest idle, because parallel code is hard to write. In Weft you write the plain recursive function, search or sort. Calls that don't depend on each other run at the same time, on as many cores as you give it. You write no threads, tasks or locks.

### Parallel code races

Threads race when two of them change the same value. Weft's type checker counts how many times each value is used, like Rust's move and `Copy`. Numbers can be used freely. Other values are used once unless you mark them `shared`, and a shared value is never changed:

```
2:9: `xs` has quantity `once` but is used more than once
  help: mark it `shared` to share it, as `shared xs: Array` or `let shared xs = …;`
```

### Garbage collectors pause

Weft has no collector. Each rewrite frees the memory it consumed the moment it fires. Values nobody uses are taken apart in parallel with everything else. So a run needs memory only for what is live: the runtime's `fib(32)` does 31.7 million steps on 8 threads in a heap of 64 KB.

### Fixed-size work should compile to fixed code

Vectors carry their length in their type, `Vec<Nat, 8>`, and the compiler makes one copy of a function per length. `sort(v)` compiles to a sorting network sized to the vector. Every comparison is laid out ahead of time, and comparisons that don't depend on each other run at once.

## Why interaction nets

An interaction net is a graph program in which every node has one principal port, and computation rewrites pairs of nodes joined at their principal ports. Each rewrite touches only the two nodes involved, so rewrites never conflict: any order gives the same answer, and many can run at once. A program's parallelism comes from its data dependencies, with no threads or locks in the source. [How Weft runs](docs/how-weft-runs.md) shows this with pictures of real runs.

## Getting started

### Install

Weft needs Rust 1.85 or later ([rustup.rs](https://rustup.rs)). Install the `weft` command from the 0.0.0 release:

```bash
cargo install --git https://github.com/SpencerWoolfson/weft --tag v0.0.0 host
```

`host` is the name of the package that holds the `weft` command. A clean release build took 11 seconds on an Apple M3. To work on Weft itself, clone the repository and run `cargo install --path crates/host` from it instead.

### Run an example

The example programs are in the repository, so clone it first:

```bash
git clone https://github.com/SpencerWoolfson/weft.git && cd weft
```

```bash
weft run programs/gcd.wf
```

```
1335
```

`weft` runs on every core your machine has. Add `--time` to see how many interactions the run took and how long it took, and `--threads 1` to run on the single-threaded reference runtime:

```bash
weft run --time programs/tictactoe.wf
```

### Write your own

This program adds up a column of a CSV file. Save it as `total.wf`:

```rust
struct Player { name: String, score: Nat }
enum List<T> { Nil, Cons(T, List<T>) }

fn total(players: List<Player>) -> Nat {
    match players {
        Nil => 0,
        Cons(Player { score, .. }, rest) => score + total(rest),
    }
}

fn main(players: List<Player>) -> Nat {
    total(players)
}
```

Save this beside it as `scores.csv`:

```
name,score,team
ada,36,red
alan,41,blue
grace,29,red
```

Then run the program on the file:

```bash
weft run total.wf scores.csv
```

```
106
```

`weft` reads the file at the type of `main`'s parameter. Each row becomes a `Player`, whose fields take the columns of the same name, and the column `team`, which `Player` doesn't have, is ignored. The same program reads a `.json` file holding a list of objects. Results print the way Weft writes them: `[4, 8, 12]`, `(7, true)`, `Cons(1, Nil)`.

[Getting started](docs/getting-started.md) goes on from here: recursion, enums, sharing a value, and reading input, in about ten minutes. `weft help` lists every command and option. `weft` also runs `.sexpr` programs, written in the S-expression core that `.wf` programs compile to.

## Documentation

- [Getting started](docs/getting-started.md): a ten-minute tour, from installing to recursion, enums, sharing and input.
- [Language reference](docs/reference.md): syntax, types, quantities, enums and structs, console and file input, with the S-expression core in an appendix.
- [How Weft runs](docs/how-weft-runs.md): interaction nets and the runtime, with pictures of real runs.
- [Example programs](programs/): N-queens, merge sort, Sudoku, alpha-beta search, a bytecode interpreter and more.
- [Changes](CHANGELOG.md): what each release added.

## What's in 0.0.0

**The language.** Functions, `let`, `if`, `match` with nested patterns, closures and the pipe `|>`; enums with type parameters and structs with named fields; vectors whose length is part of their type, with `sort` compiled to a sorting network; numbers, Booleans, 32-bit machine words, strings and arrays. The checker enforces quantities: a value used twice must be marked `shared`.

**Running.** `weft run` runs a program on every core, or on the single-threaded reference runtime with `--threads 1`. Both runtimes run every interaction rule and agree on every test program, in answer and in number of steps. Input comes from stdin or from files: CSV and JSON read at `main`'s parameter types, and other text as words or lines.

**Not yet.**
- Output is stdout only, and input files are read whole before the run starts.
- A program is one file, with no imports.
- Struct fields are taken apart with a pattern; `p.name` doesn't exist yet.
- Array-heavy programs don't speed up with threads yet, because one lock guards the store of arrays and strings.
- Speed per step: see "Is it fast?" under [Questions](#questions).

Weft's version numbers follow [semantic versioning](https://semver.org) for versions before 1.0: while the first number is 0, a change in the second number (0.1, 0.2) may break programs, and a change in the third (0.0.1) only fixes bugs. [CHANGELOG.md](CHANGELOG.md) says what changed in each.

## Where it's going

Weft's goal is fast, safe parallel programs, in that order of priority: safe first, then parallel, then fast. Quantities come from a quantitative type theory; Weft implements its fragment with three quantities, and the full theory is the long-term specification. Running one program across several machines is a research goal for after 1.0.

## Questions

**How is this different from Bend and HVM?**
Several projects compile to interaction nets. HVM2 is a fast runtime for them, Bend is a Python-like language on HVM, and Vine is a Rust-like language on its own net format, Ivy. Weft has its own runtime and a type checker that tracks vector lengths and how often each value is used (above). Its runtime also binds a function's arguments in one step when they are already in place, rather than rewriting node by node.

**Is it fast?**
It is fast at running in parallel, and slower per step than it will be. On one thread HVM2's compiled C runs `fib(27)` about 3.6 times faster than Weft ([`bench/head-to-head/`](bench/head-to-head/)). A tight sequential loop is far slower than native code. Weft still interprets each function's graph; compiling functions, and running tight loops as native code, are planned.

**What programs suit it?**
Recursive, tree-shaped and search code: divide and conquer, game search, solvers, sorting, simulations.

**Can I use it in production?**
Not yet. The syntax, output format and performance will change before a 1.0.

**Is it proved correct?**
Not yet. Tests check that both runtimes and a reference evaluator agree on every test program, in answer and in number of steps. A Lean 4 project models nets with the aim of proofs; it is partial and on hold.

**Why "Weft"?**
In weaving, the weft is the cross thread that binds the warp into one fabric. Computing grew up on the loom: Jacquard's loom read punched cards in 1804, and Ada Lovelace wrote that Babbage's engine "weaves algebraical patterns" the way it weaves flowers. GPUs still call their thread groups *warps*, after weaving. Weft is the thread that runs across them. No threads, just weft.

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md) for the build, the repository layout and where design decisions are recorded.

## License

MIT. See [LICENSE](LICENSE).
