#!/bin/bash
# Time `.wf` programs on 1, 2, 4 and 8 threads with `weft run --threads` (best of 5, ms; compiling excluded).
# One thread is the single-threaded reference runtime. Copies of the corpus programs are scaled up
# into $OUT first, since the corpus sizes are for tests and finish in under 25 ms.
#
#   cargo build --release -p host && bench/wf-threads/run.sh > results.csv
set -e
cd "$(dirname "$0")/../.."
OUT=${OUT:-$(mktemp -d)}
mk() { sed "s/$2/$3/" "programs/$1.wf" > "$OUT/$1.wf"; }
mk collatz 'sum_range(1, 512)' 'sum_range(1, 50000)'
mk mandelbrot 'sum_rows(0, 16, 16)' 'sum_rows(0, 200, 200)'
mk minimax 'build(4, 1)' 'build(20, 1)'
mk nqueens 'queens(6)' 'queens(10)'
mk nqueens-list 'queens(6)' 'queens(9)'
mk msort 'gen(1000, 7)' 'gen(100000, 7)'
mk sieve 'array(1000), 2, 1000' 'array(1000000), 2, 1000000'
mk histogram 'gen(3000, 7)' 'gen(300000, 7)'
cp programs/tictactoe.wf "$OUT/"
cat > "$OUT/fib.wf" <<'WF'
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
WF
ms() { python3 -c "import re,sys;m=re.match(r'([\d.]+)(ns|µs|ms|s)\$',sys.argv[1]);print(float(m.group(1))*{'ns':1e-6,'µs':1e-3,'ms':1,'s':1000}[m.group(2)])" "$1"; }
echo "program,interactions,t1_ms,t2_ms,t4_ms,t8_ms,answers_agree"
for f in "$OUT"/*.wf; do
  row=""; first=""; agree=yes
  for t in 1 2 4 8; do
    best=""
    for i in 1 2 3 4 5; do
      out=$(./target/release/weft run --threads $t --nodes 16777216 --time "$f" 2>&1 </dev/null)
      res=$(echo "$out" | head -1); line=$(echo "$out" | tail -1)
      n=$(echo "$line" | awk '{print $1}'); v=$(ms "$(echo "$line" | awk '{print $4}')")
      if [ -z "$best" ] || python3 -c "import sys;sys.exit(0 if $v < $best else 1)"; then best=$v; fi
      if [ -z "$first" ]; then first=$res; elif [ "$res" != "$first" ]; then agree=no; fi
    done
    row="$row,$best"
  done
  echo "$(basename "$f" .wf),$n$row,$agree"
done
