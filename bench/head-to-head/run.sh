#!/usr/bin/env bash
# Head-to-head driver (Phase 0: fib). Outside the Cargo workspace.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
HARNESS="$(cd "$(dirname "$0")" && pwd)"
PROG="${1:-fib}"
SYSTEM="${2:-ours}"
DATE="${DATE:-$(date +%Y-%m-%d)}"
MACHINE="${MACHINE:-m3}"
REPO_COMMIT="$(git -C "$ROOT" rev-parse --short HEAD 2>/dev/null || echo unknown)"
RESULTS_DIR="$HARNESS/results"
mkdir -p "$RESULTS_DIR"
CSV="$RESULTS_DIR/${DATE}-${MACHINE}.csv"

# Prefer tools on PATH (cargo bin, homebrew).
export PATH="${HOME}/.cargo/bin:/opt/homebrew/bin:${PATH}"

header_if_needed() {
  if [[ ! -f "$CSV" ]]; then
    echo 'date,machine,program,system,mode,threads,n,answer,wall_s,interactions,ips_or_mips,wpi,peak_rss_bytes,repo_commit,tool_commit,notes' >"$CSV"
  fi
}

append_row() {
  local system="$1" mode="$2" threads="$3" n="$4" answer="$5" wall_s="$6"
  local interactions="${7:-}" ips="${8:-}" wpi="${9:-}" tool_commit="${10:-}" notes="${11:-}"
  header_if_needed
  echo "${DATE},${MACHINE},${PROG},${system},${mode},${threads},${n},${answer},${wall_s},${interactions},${ips},${wpi},,${REPO_COMMIT},${tool_commit},${notes}" >>"$CSV"
  echo "wrote row → $CSV ($system $mode answer=$answer wall_s=$wall_s)"
}

# Median of 5 process wall times (seconds); prints answer on stdout from last run via file.
median_wall() {
  local outf="$1"; shift
  python3 - "$outf" "$@" <<'PY'
import subprocess, sys, time, statistics
outf = sys.argv[1]
cmd = sys.argv[2:]
times = []
out = ""
for _ in range(5):
    t0 = time.perf_counter()
    p = subprocess.run(cmd, capture_output=True, text=True)
    t1 = time.perf_counter()
    times.append(t1 - t0)
    out = (p.stdout or "") + (p.stderr or "")
    if p.returncode != 0:
        sys.stderr.write(out)
        sys.exit(p.returncode)
open(outf, "w").write(out)
print(f"{statistics.median(times):.9f}")
PY
}

run_ours_fib() {
  local n="${N:-10}"
  local ic="$HARNESS/fib/main.ic"
  local tmp_ic=""
  if [[ "$n" != "10" ]]; then
    tmp_ic="$(mktemp /tmp/fib.ic.XXXXXX)"
    sed "s/#10u/#${n}u/" "$ROOT/crates/runtime/programs/fib.ic" >"$tmp_ic"
    ic="$tmp_ic"
  fi
  local bin="$ROOT/target/release/runtime"
  if [[ ! -x "$bin" ]]; then
    (cd "$ROOT" && cargo build --release -p runtime)
  fi
  local outf wall answer interactions ips wpi
  outf="$(mktemp)"
  wall="$(median_wall "$outf" "$bin" "$ic")"
  answer="$(awk 'NR==1{gsub(/[#u]/,""); print; exit}' "$outf")"
  interactions="$(sed -nE 's/^([0-9]+) interactions.*/\1/p' "$outf" | head -n1)"
  ips="$(awk '/^IPS/{print $2,$3; exit}' "$outf")"
  wpi="$(awk '/^WPI/{print $2; exit}' "$outf")"
  append_row ours release-bin 1 "$n" "$answer" "$wall" "$interactions" "$ips" "$wpi" "" "phase0; process wall includes startup"
  cat "$outf"
  rm -f "$outf" ${tmp_ic:+"$tmp_ic"}
}

run_hvm2_fib() {
  local mode="${3:-run-c}"
  local n="${N:-10}"
  local hvm="$HARNESS/fib/main.hvm"
  local tmp=""
  if [[ "$n" != "10" ]]; then
    tmp="$(mktemp /tmp/fib.hvm.XXXXXX)"
    sed "s/(10 a)/(${n} a)/" "$hvm" >"$tmp"
    hvm="$tmp"
  fi
  command -v hvm >/dev/null || { echo "hvm not on PATH" >&2; exit 2; }
  local tool_commit; tool_commit="$(hvm --version 2>/dev/null | tr -d '\n' || echo unknown)"
  local outf wall answer interactions mips
  outf="$(mktemp)"
  case "$mode" in
    run) wall="$(median_wall "$outf" hvm run "$hvm")" ;;
    run-c) wall="$(median_wall "$outf" hvm run-c "$hvm")" ;;
    *) echo "hvm2 mode: run|run-c" >&2; exit 2 ;;
  esac
  answer="$(sed -nE 's/^Result: //p' "$outf" | head -n1)"
  interactions="$(sed -nE 's/^- ITRS: //p' "$outf" | head -n1)"
  mips="$(sed -nE 's/^- MIPS: //p' "$outf" | head -n1)"
  append_row hvm2 "$mode" 1 "$n" "$answer" "$wall" "$interactions" "$mips" "" "$tool_commit" "phase0; ITRS not comparable to ours; HVM2 leaves LINK uncounted"
  cat "$outf"
  rm -f "$outf" ${tmp:+"$tmp"}
}

run_bend2_fib() {
  local n="${N:-10}"
  command -v bend >/dev/null || { echo "bend not on PATH" >&2; exit 2; }
  local tool_commit; tool_commit="$(bend version 2>/dev/null | tr -d '\n' || echo unknown)"
  local src="$HARNESS/fib/main2.bend"
  local tmp=""
  if [[ "$n" != "10" ]]; then
    tmp="$(mktemp /tmp/fib.bend.XXXXXX)"
    sed "s/fib(10n)/fib(${n}n)/" "$src" >"$tmp"
    src="$tmp"
  fi
  local bin; bin="$(mktemp /tmp/fibbend.XXXXXX)"
  bend "$src" -o "$bin" >/dev/null
  chmod +x "$bin"
  local outf wall answer
  outf="$(mktemp)"
  wall="$(median_wall "$outf" "$bin")"
  answer="$(tr -d '[:space:]' <"$outf")"
  append_row bend2 "native-bin" 1 "$n" "$answer" "$wall" "" "" "" "$tool_commit" "phase0; compile time excluded; Bend 2 has no ITRS"
  cat "$outf"
  rm -f "$outf" "$bin" ${tmp:+"$tmp"}
}

case "$PROG/$SYSTEM" in
  fib/ours) run_ours_fib ;;
  fib/hvm2) run_hvm2_fib "$@" ;;
  fib/bend2) run_bend2_fib ;;
  fib/bend1)
    echo "Bend 1 not on PATH (homebrew bend is Bend 2). Gap recorded; install HigherOrderCO/Bend1 when wanted." >&2
    append_row bend1 missing 1 "${N:-10}" "" "" "" "" "" "" "phase0-gap; only Bend 2 installed"
    exit 2
    ;;
  fib/c)
    echo "native C twin for A1 not written yet (optional)" >&2
    exit 2
    ;;
  *)
    echo "usage: $0 fib <ours|hvm2|bend2|bend1> [hvm-mode]" >&2
    echo "  N=20 $0 fib ours" >&2
    exit 2
    ;;
esac
