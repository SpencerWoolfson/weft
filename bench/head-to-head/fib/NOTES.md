# A1 — naive tree-recursive Fibonacci

**Algorithm:** `fib(0)=0`, `fib(1)=1`, `fib(n)=fib(n-1)+fib(n-2)`. Label: **same algorithm**.

**Default size for Phase 0 smoke:** `n = 10` → answer **55** (below 2²⁴ for HVM2).

| n | fib(n) |
|---|-------:|
| 10 | 55 |
| 20 | 6765 |
| 24 | 46368 |
| 27 | 196418 |
| 30 | 832040 |

## Programs

| File | System | Status |
|------|--------|--------|
| [`main.ic`](main.ic) | ours (`runtime/programs/fib.ic`) | **Ready** |
| [`main.hvm`](main.hvm) | HVM2 | **Ready** |
| [`main2.bend`](main2.bend) | Bend 2 | **Ready** (Nat-fuel `match`; algorithm ported, not Bend encodings) |
| `main.bend` | Bend 1 | **Gap** — Bend 1 not installed (`bend` on PATH is Bend 2.0.40) |
| `main.c` | native twin | **Pending** (optional for A1) |

## Run

```bash
./bench/head-to-head/run.sh fib ours
./bench/head-to-head/run.sh fib hvm2          # default run-c
./bench/head-to-head/run.sh fib hvm2 run      # Rust interpreter
./bench/head-to-head/run.sh fib bend2
N=20 ./bench/head-to-head/run.sh fib ours
```
