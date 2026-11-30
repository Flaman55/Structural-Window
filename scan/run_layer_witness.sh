#!/usr/bin/env bash
# Shifted-window witnesses of Goldbach layer targets at several scales (CPU, single thread).
# Run from Windows:
#   wsl -d Ubuntu -- bash "/mnt/h/OneDrive/RelationalMathematics/Structural Window/scan/run_layer_witness.sh"
# Optional environment: LENGTH (window per scale, default 1e8), KMAX, KCOUNT, MIN_GAP.
set -uo pipefail
D="$(cd "$(dirname "$0")" && pwd)"
OUT="$D/results"
LENGTH="${LENGTH:-100000000}"
KMAX="${KMAX:-1000000}"
KCOUNT="${KCOUNT:-10000}"
MIN_GAP="${MIN_GAP:-8}"
mkdir -p "$OUT"
gcc -O2 -march=native -o "$OUT/layer_witness" "$D/layer_witness.c" -lm || exit 1
for e in 9 10 11 12 13 14 15 16 17 18; do
  START="1$(printf '%0*d' "$e" 0)"
  echo "=== 1e$e  $(date -Is)"
  "$OUT/layer_witness" "$START" "$LENGTH" "$OUT/layer_1e$e.csv" "$KMAX" "$KCOUNT" "$MIN_GAP"
  echo "exit $?"
done
# one line per scale: worst k*, max k*/log^2 r, worst and mean j* (position in the base)
{
  echo "scale,layers,composite_offsets,failures,worst_kstar,log2r_at_worst,max_kstar_over_log2r,worst_jstar,mean_jstar"
  for e in 9 10 11 12 13 14 15 16 17 18; do
    S="$OUT/layer_1e$e.csv.summary"; [ -f "$S" ] || continue
    L=$(sed -n 2p "$S"); W=$(sed -n 3p "$S"); R=$(sed -n 4p "$S"); J=$(sed -n 5p "$S")
    echo "1e$e,$(echo "$L" | sed -E 's/layers=([0-9]+) composite_offsets=([0-9]+) failures\(k\*>KMAX\)=([0-9]+)/\1,\2,\3/'),$(echo "$W" | sed -E 's/worst k\*=(-?[0-9]+) .*log\^2 r=([0-9.]+)/\1,\2/'),$(echo "$R" | sed -E 's/max k\*\/log\^2 r = ([0-9.]+).*/\1/'),$(echo "$J" | sed -E 's/worst j\*=(-?[0-9]+) .*mean j\*=([0-9.]+)/\1,\2/')"
  done
} > "$OUT/scales.csv"
cat "$OUT/scales.csv"
echo "=== done $(date -Is)"
