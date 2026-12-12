# How Weft runs

**Your computer has eight cores, or sixteen, or a GPU with thousands. Most programs use one.** Weft is a language where you write the plain program, a recursive function or a sort or a search, and it runs on every core you have. You don't write threads or locks. This page shows how, with pictures of real programs running.

## The golden age of speed-ups

**For thirty years, programs got faster without anyone touching them.** Every new chip ran the same code faster. Around 2005 that stopped: making one core faster began to cost more power than a chip can shed as heat. Chips grew wider instead: more cores, wider vector units, and GPUs with thousands of small cores.

**So the speed-ups now come from software.** In "There's plenty of room at the Top" (*Science*, 2020), Leiserson and his co-authors argue that after Moore's law, performance gains come from the top of the stack: algorithms, software and the way they use hardware. Their example is a matrix multiplication that runs about 60,000 times faster as tuned, parallel, vectorized C than as plain Python, on the same machine. Algorithms are a large part of it too. Sherry and Thompson ("How Fast Do Algorithms Improve?", *Proceedings of the IEEE*, 2021) studied 113 families of algorithms and found that for large problems, 43% of them improved as fast as Moore's law or faster.

**This is a golden age for speed.** Hardware has never been wider, and the room for software to use it has never been larger. The catch is that most of that room needs parallel code, and parallel code is the hardest code to write. Threads race. Locks deadlock. A bug can show up once in a thousand runs. So most programs leave most of the machine idle.

**Weft's bet is that parallelism should come from the shape of the program, not from the programmer.** If two parts of a computation don't depend on each other, they should run at once, without you saying so. The rest of this page shows the idea that makes that work: the interaction net.

## A program is a graph that rewrites itself

**Weft compiles your program to a graph of small nodes joined by wires.** Each node has one special port, its *principal port*. When two nodes meet at their principal ports, they form a pair that can fire, and a fixed rule replaces the pair with a few new nodes. That rewrite is one *interaction*. A run is interactions until no pair is left; what remains is the answer.

Here are three of the rules. In each picture the orange arc joins two principal ports that have met:

![Three rules shown before and after. Compute: the number 3 meets a plus node holding 4 and becomes 7. Copy: the number 5 meets a copy node and becomes two 5s. Erase: an eraser meets a node and becomes two erasers.](img/how-weft-runs/rules.svg)

- **Compute.** A number meets an operation that is waiting for it, and the result takes its place.
- **Copy.** A value meets a copier, a `dup` node, and comes out twice. This is how a variable used twice gets its value to both places, and it happens only when the value arrives.
- **Erase.** An eraser meets a node, frees it, and sends an eraser down each of its wires. Values nobody uses are cleaned up this way.

Weft has eight rules in all: these three, plus rules for calling a function, choosing a branch, two combinator rules from the theory, and erasing a leaf. The whole runtime is those rules and a loop that finds pairs to fire.

**Every rule touches only the two nodes that met.** Nothing else in the graph is read or written. So two pairs never share a node, and firing one can never break the other. That gives the property everything else rests on: **any order of firing gives the same answer in the same number of steps.** So all the pairs that are ready can fire at the same time, on as many cores as there are pairs. No locks are needed to keep them apart, because there is nothing to keep apart.

## Watch it run

Here is the textbook recursive Fibonacci, in Weft:

```
fn fib(n: Nat) -> Nat {
    match n {
        0 => 0,
        1 => 1,
        k => fib(k - 1) + fib(k - 2),
    }
}

fn main() -> Nat {
    fib(6)
}
```

There is nothing parallel in it. It's the version every course says not to use, because it does so much work. Here is its graph at the start of the run. One pair is ready: the number 6 has met the `match`, drawn as `?`:

![Round 0 of fib(6): the number 6 meets a branch node. One interaction fires.](img/how-weft-runs/fib6-round-0.svg)

The runtime fires every ready pair, then looks again. Call each pass a *round*. The match picks the third arm, which calls `fib` twice. Each call, in turn, matches and calls `fib` twice. Ten rounds in, the graph looks like this:

![Round 10 of fib(6): thirteen interactions fire at once. Four copy nodes each meet a number, one sum computes, and eight erasers clean up.](img/how-weft-runs/fib6-round-10.svg)

Thirteen pairs fire in this one round. Four calls copy their argument (`n` is used twice: once for `k - 1`, once for `k - 2`). One sum computes. Eight erasers clean up arms of the `match` that weren't taken. None of them waits for another.

**Count the pairs in every round and you get the program's parallelism.** Here is `fib(10)`:

![fib(10): 794 interactions in 46 rounds, 17.3 at once on average and 84 at most. The bars rise 1, 2, 4, 8, 16, 32 and peak at 84 before falling back to 1.](img/how-weft-runs/fib10-profile.svg)

The work doubles every few rounds as calls fan out, 1, 2, 4, 8, 16, 32, peaks at 84 interactions at once, then narrows as the sums add back up. With one core per pair, the run would take 46 steps instead of 794. **Nobody wrote a thread. The parallelism is the shape of the recursion.**

## The shape decides

Weft doesn't invent parallelism. It finds what is there. This loop adds 10 + 9 + … + 1, and each step needs the total from the step before:

```
fn sum(n: Nat, acc: Nat) -> Nat {
    match n {
        0 => acc,
        k => sum(k - 1, acc + k),
    }
}
```

On the same scale as `fib(10)`, its profile is flat: one or two interactions per round, because a chain is a chain.

![sum(10), drawn on the same axis as fib(10): 51 interactions in 31 rounds, never more than 2 at once.](img/how-weft-runs/loop-profile.svg)

**The programs that light up are the ones shaped like trees:** divide and conquer, game-tree search, recursion over trees, and sorting. Weft compiles `sort(v)` on a vector of known length into a *sorting network*, a fixed pattern of comparisons in which every comparison in a layer is independent of the others:

```
fn main() -> Vec<Nat, 8> {
    sort([37, 12, 51, 8, 23, 4, 19, 31])
}
```

![Sorting 8 numbers: 140 interactions in 23 rounds, with up to 20 at once.](img/how-weft-runs/sort8-profile.svg)

## Memory without a garbage collector

**Every rule frees the nodes it consumes, the moment it fires.** The erase rule above is the whole garbage collector: when a value is no longer needed, an eraser walks through it and frees it piece by piece, in parallel with everything else. There is no pause, no collector thread and no heap scan.

So a run needs memory for the live graph only, not for all the work it has done. The runtime's own `fib(32)` does 31.7 million interactions and finishes on 8 threads in a heap of 4,096 nodes, 64 KB.

## Safe by counting

**Copying is a rule, so the language has to know what may be copied.** A number can be copied freely. A large array shouldn't be copied by accident, and some things, such as a console stream, can't be copied at all. Weft's type checker tracks how many times each value is used. Numbers and Booleans may be used any number of times; other values are used once unless you mark them `shared`. If you know Rust, this is `Copy` and move:

```
fn len2(xs: Array) -> Nat {
    len(xs) + len(xs)
}
```
```
2:9: `xs` has quantity `once` but is used more than once
  2:9  `xs`
  2:19  `xs`
  help: mark it `shared` to share it, as `shared xs: Array` or `let shared xs = …;`
```

**This is what makes the parallelism safe.** A value used once has one owner, so the runtime can update it in place: `set` changes an array in place when nothing else holds it. A value marked `shared` is never changed, so every reader sees the same thing. Nothing is both shared and changing, and that is the mix that makes threads race. The [language reference](reference.md#quantities) has the full rules.

## On real cores

The runtime has two versions: a single-threaded one, which is the reference, and a multithreaded one, which must agree with it on every answer and every interaction count. Our tests check that program by program.

Here are Weft programs, compiled from `.wf` source and run with `weft run --threads`, on a base Apple M3 with 4 performance cores and 4 efficiency cores. Best of five runs, compiling excluded; one thread is the single-threaded runtime:

| Program | Interactions | 1 thread | 4 threads | 8 threads | Speed-up |
|---|--:|--:|--:|--:|--:|
| N-queens, n = 10 | 12.2 M | 538 ms | 159 ms | 109 ms | 4.9× |
| Mandelbrot, 200 × 200 | 3.4 M | 147 ms | 45 ms | 31 ms | 4.7× |
| `fib(30)` | 12.1 M | 467 ms | 163 ms | 113 ms | 4.1× |
| Minimax, depth 20 | 14.7 M | 718 ms | 234 ms | 194 ms | 3.7× |
| Tic-tac-toe, full game | 66.3 M | 2,780 ms | 1,280 ms | 812 ms | 3.4× |

Same programs, same answers, same interaction counts on every column. The only thing that changed is how many cores fired them. The script that made this table is `bench/wf-threads/run.sh`; run it on your machine.

## Where Weft is today

Weft is young, and we'd rather you hear its limits from us:

- **Per interaction it is slower than HVM2,** the fastest interaction-net runtime. On the same M3, `fib(27)` takes about 3.6 times as long as HVM2's compiled C (`bench/head-to-head/`). Weft still interprets each function's graph; compiling them is planned.
- **A tight sequential loop is far slower than native code.** Bend compiles such loops to C and wins by about 50 times on a million-step sum. Weft's plan is to run such loops outside the net, as native code, and keep the net for the parallel structure.
- **Not every program speeds up.** Array-heavy programs don't scale yet, because one lock guards the store of arrays and strings. Two threads are often no faster than one, and merge sort gets slower past 4 threads; the [measurements](../bench/wf-threads/2026-11-29-m3.csv) show all of it.

## See your own program run

Run any program on as many threads as you like:

```bash
weft run --threads 8 --time program.wf
```

Every picture on this page came from a real run. You can make them for any program whose `main` takes no input:

```bash
weft trace trace.json program.wf
```

```bash
node viz/export.mjs trace.json out --title "my program"
```

That writes one SVG per round, `profile.svg`, and `viewer.html`, a page that steps through the run with ← and →. A trace stops past 2,000 rounds or 2,000 live nodes, since a picture of a bigger graph can't be read; use a small input.

## Further reading

- [The language reference](reference.md): everything you can write in Weft.
- Yves Lafont, "Interaction Combinators" (1997): the paper the runtime's nodes come from.
- C. E. Leiserson et al., "There's plenty of room at the Top: What will drive computer performance after Moore's law?", *Science* 368 (2020).
- Y. Sherry and N. C. Thompson, "How Fast Do Algorithms Improve?", *Proceedings of the IEEE* 109(11) (2021).
