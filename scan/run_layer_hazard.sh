#!/usr/bin/env bash
# Hit rate per base position in the shifted windows, against 2/ln(c+k) and the local
# (singular-series) correction, at several scales (CPU, single thread).
# Run from Windows:
#   wsl -d Ubuntu -- bash "/mnt/h/OneDrive/RelationalMathematics/Structural Window/scan/run_layer_hazard.sh"
# Optional environment: LENGTH (window per scale, default 1e8), KMAX, MIN_GAP, PMAX.
set -uo pipefail
D="$(cd "$(dirname "$0")" && pwd)"
OUT="$D/results"
LENGTH="${LENGTH:-100000000}"
KMAX="${KMAX:-1000000}"
MIN_GAP="${MIN_GAP:-8}"
PMAX="${PMAX:-1000}"
mkdir -p "$OUT"
gcc -O2 -march=native -o "$OUT/layer_hazard" "$D/layer_hazard.c" -lm || exit 1
for e in 9 10 11 12 13 14 15 16 17 18; do
  START="1$(printf '%0*d' "$e" 0)"
  echo "=== 1e$e  $(date -Is)"
  "$OUT/layer_hazard" "$START" "$LENGTH" "$OUT/hazard_1e$e.csv" "$KMAX" "$MIN_GAP" "$PMAX" 2>&1 | tee "$OUT/hazard_1e$e.log"
done
echo "=== done $(date -Is)"
