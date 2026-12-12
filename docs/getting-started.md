# Getting started

This page takes you from nothing to a Weft program that runs on every core, in about ten minutes.
It covers installing `weft`, running a program, recursion and enums, the one rule the type checker
adds to what you know from other languages, and reading input. The
[language reference](reference.md) has the rest.

## Install

Weft needs Rust 1.85 or later ([rustup.rs](https://rustup.rs)). Install the `weft` command:

```bash
cargo install --git https://github.com/SpencerWoolfson/weft --tag v0.0.0 host
```

`host` is the name of the package that holds the `weft` command. Check that it works:

```bash
weft version
```

```
weft 0.0.0
```

## Hello, Weft

Save this as `hello.wf`:

```rust
fn main() -> Lines {
    println("Hello, Weft!")
}
```

```bash
weft run hello.wf
```

```
Hello, Weft!
```

A program's entry point is `main`, and what it returns is what it prints. `Lines` is console text,
one line per entry, and `println` adds a line to it. There is no print statement: output is a value
that `main` returns.

## A function that runs in parallel

Save this as `fib.wf`:

```rust
fn fib(n: Nat) -> Nat {
    match n {
        0 => 0,
        1 => 1,
        k => fib(k - 1) + fib(k - 2),
    }
}

fn main() -> Nat {
    fib(30)
}
```

`Nat` is a whole number from 0 up. A `match` on a `Nat` tries `0`, then `1`, and the last arm, `k`,
takes any other value. A function's last expression is its result, so there is no `return`.

Run it with `--time` to see how much work it did, then again on one thread:

```bash
weft run --time fib.wf
```

```
832040
12116414 interactions in 107.05ms on 8 threads
```

```bash
weft run --time --threads 1 fib.wf
```

```
832040
12116414 interactions in 475.45ms on 1 thread
```

Those times are from an 8-core Apple M3; yours will differ. The answer and the number of
interactions are the same on any machine and any number of threads. An **interaction** is one step
of the runtime: one rewrite of two nodes of the program's graph ([How Weft runs](how-weft-runs.md)
shows what that means). Only the time changes, because `fib(k - 1)` and `fib(k - 2)` don't depend
on each other, so Weft runs them at the same time. You didn't write any threads.

## Your own types

An **enum** is a type you declare by listing its variants. This one is a binary tree of numbers.
Save it as `tree.wf`:

```rust
enum Tree {
    Leaf(Nat),
    Node(Tree, Tree),
}

fn build(depth: Nat, n: Nat) -> Tree {
    match depth {
        0 => Leaf(n % 100),
        d => Node(build(d - 1, 2 * n), build(d - 1, 2 * n + 1)),
    }
}

fn sum(t: Tree) -> Nat {
    match t {
        Leaf(n) => n,
        Node(l, r) => sum(l) + sum(r),
    }
}

fn main() -> Nat {
    sum(build(20, 0))
}
```

```bash
weft run tree.wf
```

```
51903600
```

`Leaf(n)` builds a variant, and a `match` takes one apart, with one arm per variant. `build` makes a
tree with about a million leaves, and `sum` adds them up. Both halves of every `Node` are built,
and summed, in parallel.

Arithmetic on `Nat` is checked. Without the `% 100`, the sum passes 2^32 and the run stops:

```
error: overflow: 3355435008 + 3623870464
```

## Using a value twice

Here is the rule that is new. Add a second function that counts the leaves, and use the tree for
both:

```rust
fn leaves(t: Tree) -> Nat {
    match t {
        Leaf(_) => 1,
        Node(l, r) => leaves(l) + leaves(r),
    }
}

fn main() -> (Nat, Nat) {
    let t = build(3, 0);
    (sum(t), leaves(t))
}
```

The checker rejects it:

```
29:10: `t` has quantity `once` but is used more than once
  29:10  `t`
  29:21  `t`
  help: mark it `shared` to share it, as `shared t: Tree` or `let shared t = …;`
```

A **quantity** is a mark on a name that says how many times it may be used. It works like Rust's
move and `Copy`: numbers and Booleans can be used any number of times, and other values, such as a
`Tree`, once, unless you mark them `shared`. Do what the message says:

```rust
fn main() -> (Nat, Nat) {
    let shared t = build(3, 0);
    (sum(t), leaves(t))
}
```

```
(28, 8)
```

The tree is built once, and `sum` and `leaves` both read it. A shared value can't be changed, so
the two can run at the same time without racing. That is how Weft stays safe in parallel without
locks: the checker knows which values are shared, and shared values never change.

## Reading input

`main`'s parameters are the program's input. A `Stream` parameter reads numbers separated by
spaces or newlines. Change `fib.wf`'s `main` to read `n`:

```rust
fn main(input: Stream) -> Nat {
    let (n, _) = read(input);
    fib(n)
}
```

`read` returns the first number and the rest of the stream, and `_` drops the rest. With no input
file, `weft` gives a one-parameter `main` its stdin:

```bash
echo 25 | weft run fib.wf
```

```
75025
```

A file name after the program works too: `weft run fib.wf n.txt`. A `.csv` or `.json` file is read
at the type of the parameter, so a `main` that takes a list of structs gets one struct per row. The
README's [Write your own](../README.md#write-your-own) builds one, and the reference covers
[CSV and JSON](reference.md#reading-csv-and-json-files) in full.

## Where next

- **Read programs.** [`programs/`](../programs/) has N-queens, merge sort, Sudoku, alpha-beta
  search, Mandelbrot and a bytecode interpreter, each in `.wf`. The comment at the top of each
  says what it computes.
- **Look things up.** The [language reference](reference.md) covers every type, operator and form:
  closures, generic enums, structs, vectors whose length is part of their type, arrays and strings.
- **See how it runs.** [How Weft runs](how-weft-runs.md) explains interaction nets with pictures of
  real runs, and `weft trace` records your own program for the same drawings.
- **Get highlighting.** [`editors/wf/`](../editors/wf/) colours `.wf` files in VS Code and Cursor.
- **Tell us what broke.** Weft is at 0.0.0, so things will. [CONTRIBUTING.md](../CONTRIBUTING.md)
  says how to report a bug.
