"""
witness_verify_stepbound.py -- correct-methodology replacement for
witness_verify_warehouse.py + witness_scan7_orchestrator.py, testing the PRECISE claim
formalized as `WitnessStepBound` in the companion `StructuralGoldbach` Lean formalization's
`MovingCeiling.lean`:

    WitnessStepBound : Prop :=
      exists D d : Real, 0 < D and 0 < d and forall k n : Nat, top k < n -> n <= top (k+1) ->
        Even n -> exists p q : Nat, (p:Real) <= D * ((k:Real)+1)^d and p.Prime and q.Prime
          and p + q = n

measured constants (Python, witness_scan.py, no exception to k=26, base ~ 81.6e6):
D ~ 3, d ~ 2.

WHY THIS REPLACES THE EARLIER TWO SCRIPTS (2026-07-25): witness_verify_warehouse.py and
witness_scan7_orchestrator.py both only checked "does ANY witness exist under a flat
WITNESS_CAP=200,000" -- a constant with no connection to the theory's own predicted
bound. At the scales those scripts actually run at (k~42 at n~6e12, k~62 at n~4.1e18),
D*(k+1)^2 with the measured constants is only ~5,500-12,000 -- 17-36x tighter than
200,000. So the earlier scripts could only ever have caught a catastrophic, Goldbach-
level failure; they could not catch (and did not check for) a witness that exists but
still VIOLATES WitnessStepBound's specific measured constants. Per Artur (2026-07-25):
"a missing even number is a counterexample that disproves the whole structural sieve
theory in Goldbach" -- what counts as a counterexample to the STRUCTURAL theory is exceeding the
theory's own predicted ceiling, D*(k+1)^d, not exceeding an arbitrary safety margin.
This script checks the exact ceiling, per n, against its own cascade step.

UNIFIED RANGE, ONE MECHANISM: covers n=4 through --target in a single run/checkpoint
(previously split into two scripts/checkpoints at the warehouse's own coverage). The
base needed for the WHOLE target range (primes up to sqrt(target)) is generated ONCE, in
memory, via primesieve (see prime_source_primesieve.py) -- and every chunk uses a
dynamically-sized PREFIX of it (up to sqrt(chunk_hi) -- free numpy slicing, no
regeneration, no re-scan), so small-n chunks near the start aren't paying the full-base
cost, and large-n chunks near the target automatically get the larger prefix they
actually need. No separate "disk lookup" vs "trial division" code path -- validated
2026-07-25 that witness_scan7_bigbase.py's sieve_window_bigbase mechanism reproduces
sympy ground truth exactly.

BASE SOURCE (2026-08-06): originally loaded from a pre-built disk warehouse of primes
(H:\Prime_Storage\STORAGE_BIG\Range_0, 1819 files, 1.6TB, coverage up to
~6e12). That warehouse has since been deleted -- the sibling "Prime Storage"
project moved to on-the-fly primesieve generation and reached performance high enough
(measured: ~4.65s to generate all 50,847,534 primes up to 10^9, vs. ~24s just to load
158M primes from warehouse files at a comparable scale) that pre-generating and storing
a multi-terabyte warehouse is no longer worth it for any consumer, this script included.
The base is now generated directly via prime_source_primesieve.generate_primes_up_to()
-- same output shape (sorted numpy int64 array), zero disk I/O, zero warehouse
dependency, no cap on how far the base can reach beyond whatever disk space a warehouse
would have needed.

WITNESS_CAP=200,000 is kept as a hard backstop distinct from the StepBound check: if no
witness at all turns up within it, that's flagged as a (far more severe) SmallWitness/
Goldbach-level failure, separately from a StepBound-specific violation (witness found,
but bigger than D*(k+1)^d).

Usage:
    python3 witness_verify_stepbound.py --target 4100000000000000000 --chunk-width 200000000
    (Ctrl+C any time; checkpoint: witness_verify_stepbound.ckpt by default; --chunk-width
    is safe to change on a resume, same as witness_scan7_orchestrator.py)
"""
import argparse
import json
import math
import os
import sys
import time

import numpy as np

import prime_source_primesieve

WITNESS_CAP = 200_000
DRUM_SIZE = 2_000
INT64_SAFE = 1 << 62
DEFAULT_TARGET = 4_100_000_000_000_000_000
DEFAULT_CHUNK_WIDTH = 200_000_000
# anchored to this script's OWN folder, not the caller's current working directory --
# fixes a real usability problem in the earlier scripts (witness_scan7_orchestrator.py,
# witness_verify_warehouse.py): a bare relative filename lands wherever the terminal's
# cwd happened to be when python3 was invoked, which is easy to lose track of.
CKPT_PATH_DEFAULT = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                  "witness_verify_stepbound.ckpt")

# WitnessStepBound's measured constants (StructuralGoldbach/MovingCeiling.lean docstring,
# Python witness_scan.py, no exception to k=26, base ~81.6e6).
STEPBOUND_D = 3.0
STEPBOUND_d = 2.0


def sieve_window_bigbase(lo, hi, prime_blocks, alive=None):
    window_size = hi - lo
    if alive is None:
        alive = np.ones(window_size, dtype=bool)
    for block in prime_blocks:
        n = len(block)
        for start in range(0, n, DRUM_SIZE):
            drum = block[start:start + DRUM_SIZE]
            kotwica = int(drum[0])
            if kotwica < 2:
                for p in drum.tolist():
                    if p < 2:
                        continue
                    off = (-lo) % p
                    if lo + off == p:
                        # BUG FIXED 2026-07-25: the first multiple of p that is >= lo can
                        # be p itself, when the window's own lo falls at or below one of
                        # the base primes (only happens for the earliest cascade steps,
                        # where target=2*anchor is tiny and comparable in magnitude to
                        # the base primes used to certify it -- e.g. anchor=2, target=4,
                        # window [2,4)). Marking p as "divisible by p" would incorrectly
                        # flag the prime p itself as composite. A number is only
                        # composite if it has a PROPER divisor (p, 2p, ... but not p
                        # itself as its own "factor") -- skip to the next multiple.
                        off += p
                    if off < window_size:
                        alive[off::p] = False
                continue
            N, R = divmod(lo, kotwica)
            if N < INT64_SAFE:
                deltas = (drum - kotwica).astype(np.int64)
                beben = drum.astype(np.int64)
                N64 = np.int64(N)
                R64 = np.int64(R)
                N_mod = N64 % beben
                poprawka = (N_mod * deltas) % beben
                res = (R64 - poprawka) % beben
                offsets = (beben - res) % beben
            else:
                offsets = np.array([(-lo) % int(p) for p in drum.tolist()], dtype=np.int64)
            for i in range(len(drum)):
                off = int(offsets[i])
                p = int(drum[i])
                if lo + off == p:
                    # same fix as above, vectorized-path case
                    off += p
                if off < window_size:
                    alive[off::p] = False
    return alive


def base_prefix(full_base, needed_max):
    """Free (no I/O, no copy of the underlying data beyond a view) slice of the
    already-loaded base up to the smallest prefix that still certifies primality up to
    needed_max."""
    idx = int(np.searchsorted(full_base, needed_max, side="right"))
    return full_base[:idx]


def next_anchor(anchor, full_base):
    """Largest prime <= 2*anchor, via a windowed sieve ending at 2*anchor (reuses the
    already-loaded base, no new I/O)."""
    target = 2 * anchor
    window_width = 2_000_000  # generous margin over any plausible prime gap here
    lo = max(2, target - window_width)
    hi = target + 1
    needed_max = math.isqrt(target) + 1
    base_slice = base_prefix(full_base, needed_max)
    alive = sieve_window_bigbase(lo, hi, [base_slice])
    true_idx = np.nonzero(alive[:target - lo + 1])[0]
    if len(true_idx) == 0:
        raise RuntimeError(f"no prime found in [{lo},{target}] -- widen window_width "
                            f"in next_anchor()")
    return int(lo + true_idx[-1])


def build_cascade(target, full_base, log=True):
    anchors = [2]
    tops = [4]
    while tops[-1] <= target:
        a = next_anchor(anchors[-1], full_base)
        anchors.append(a)
        tops.append(2 * a)
        if log and len(anchors) % 10 == 0:
            print(f"[cascade] step {len(anchors) - 1}: anchor={a:,} top={tops[-1]:,}",
                  flush=True)
    return anchors, tops


def load_checkpoint(path):
    if os.path.exists(path):
        with open(path) as f:
            return json.load(f)
    return None


def save_checkpoint(path, state):
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        json.dump(state, f)
    os.replace(tmp, path)


def fmt_secs(s):
    h = int(s // 3600)
    m = int((s % 3600) // 60)
    sec = s % 60
    return f"{h}h{m:02d}m{sec:04.1f}s"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--start", type=int, default=4)
    ap.add_argument("--target", type=int, default=DEFAULT_TARGET)
    ap.add_argument("--chunk-width", type=int, default=DEFAULT_CHUNK_WIDTH)
    ap.add_argument("--checkpoint", type=str, default=CKPT_PATH_DEFAULT)
    ap.add_argument("--cascade-file", type=str, default=None,
                     help="load a ready-made cascade (anchors/tops) from a JSON file instead "
                          "of building it from scratch -- used by witness_dispatch.py so "
                          "that multiple instances over different ranges don't each "
                          "compute the same cascade independently")
    args = ap.parse_args()

    ckpt = load_checkpoint(args.checkpoint)
    if ckpt is None:
        start = args.start if args.start % 2 == 0 else args.start + 1
        ckpt = {
            "start": start, "next_n": start, "target": args.target,
            "chunk_width": args.chunk_width,
            "n_checked": 0, "n_with_witness": 0,
            "min_witness": None, "max_witness": 0, "sum_witness": 0,
            "max_ratio_to_bound": 0.0,  # diagnostic: max(found_witness / D*(k+1)^d) seen
            "cumulative_seconds": 0.0, "chunks_done": 0,
            "cascade_anchors": None, "cascade_tops": None,
        }
        print(f"[main] new run: start={start:,}  target={args.target:,}  "
              f"chunk_width={args.chunk_width:,}", flush=True)
    else:
        print(f"[main] resuming from checkpoint {args.checkpoint}: "
              f"next_n={ckpt['next_n']:,}  target={ckpt['target']:,}  "
              f"cumulative time so far={fmt_secs(ckpt['cumulative_seconds'])}  "
              f"chunks_done={ckpt['chunks_done']:,}  "
              f"max found witness/D(k+1)^d ratio={ckpt.get('max_ratio_to_bound', 0):.4f}",
              flush=True)
        if args.chunk_width != DEFAULT_CHUNK_WIDTH and args.chunk_width != ckpt["chunk_width"]:
            print(f"[main] changing chunk_width: {ckpt['chunk_width']:,} -> "
                  f"{args.chunk_width:,}", flush=True)
            ckpt["chunk_width"] = args.chunk_width

    target = ckpt["target"]
    chunk_width = ckpt["chunk_width"]

    required_base_max = math.isqrt(target) + 1
    print(f"[main] base: generating via primesieve up to sqrt(target)={required_base_max:,} "
          f"(no disk warehouse)", flush=True)

    t_load0 = time.time()
    full_base = prime_source_primesieve.generate_primes_up_to(required_base_max)
    print(f"[main] base generated ONCE into memory: {len(full_base):,} primes "
          f"in {time.time() - t_load0:.1f}s", flush=True)

    if ckpt["cascade_anchors"] is None:
        if args.cascade_file:
            with open(args.cascade_file) as f:
                casc = json.load(f)
            anchors, tops = casc["anchors"], casc["tops"]
            if tops[-1] < target:
                raise RuntimeError(f"{args.cascade_file} only goes up to top={tops[-1]:,}, "
                                    f"not enough for target={target:,}")
            print(f"[main] cascade loaded from {args.cascade_file}: {len(anchors)} steps "
                  f"(not computed from scratch -- saves time when several instances share "
                  f"the same range)", flush=True)
        else:
            print("[main] building the cascade (top k) up to the target -- a one-time "
                  "startup cost...", flush=True)
            t_casc = time.time()
            anchors, tops = build_cascade(target, full_base)
            print(f"[main] cascade ready: {len(anchors)} steps in "
                  f"{time.time() - t_casc:.1f}s, anchors {anchors[:6]}...{anchors[-3:]}",
                  flush=True)
        ckpt["cascade_anchors"] = anchors
        ckpt["cascade_tops"] = tops
        save_checkpoint(args.checkpoint, ckpt)
    else:
        anchors = ckpt["cascade_anchors"]
        tops = ckpt["cascade_tops"]
        print(f"[main] cascade from checkpoint: {len(anchors)} steps", flush=True)

    step_boundaries = np.array(tops, dtype=np.int64)  # top[k] for k=0..len-1
    small_primes = base_prefix(full_base, WITNESS_CAP)

    run_start_time = time.time()
    try:
        while ckpt["next_n"] <= target:
            n_lo = ckpt["next_n"]
            n_hi = min(target, n_lo + chunk_width - 1)
            if n_hi % 2 != 0:
                n_hi -= 1

            window_lo = max(2, n_lo - WITNESS_CAP)
            window_hi = n_hi + 1
            needed_max = math.isqrt(n_hi) + 1
            base_slice = base_prefix(full_base, needed_max)

            t0 = time.time()
            alive = sieve_window_bigbase(window_lo, window_hi, [base_slice])

            n_vals = np.arange(n_lo, n_hi + 1, 2)
            witness = np.zeros(len(n_vals), dtype=np.int64)
            unsolved = np.ones(len(n_vals), dtype=bool)
            for p in small_primes.tolist():
                if not unsolved.any():
                    break
                idx = np.nonzero(unsolved)[0]
                cand = n_vals[idx] - p
                valid = cand >= p
                ok = np.zeros(len(idx), dtype=bool)
                if valid.any():
                    ok[valid] = alive[cand[valid] - window_lo]
                found = idx[ok]
                if len(found):
                    witness[found] = p
                    unsolved[found] = False

            chunk_elapsed = time.time() - t0

            n_missing = int(unsolved.sum())
            if n_missing:
                first_missing = int(n_vals[unsolved][0])
                print(f"[main] !!!! {n_missing} n WITH NO WITNESS <= {WITNESS_CAP:,} in "
                      f"[{n_lo:,},{n_hi:,}], e.g. n={first_missing:,} -- a Goldbach/"
                      f"SmallWitness-level counterexample, not just WitnessStepBound. "
                      f"STOPPING.", flush=True)
                ckpt["cumulative_seconds"] += time.time() - run_start_time
                save_checkpoint(args.checkpoint, ckpt)
                sys.exit(1)

            # --- WitnessStepBound check: p <= D*(k+1)^d, per n's own cascade step k ---
            # k is the index with top(k) < n <= top(k+1) (Lean's own indexing). tops[i]
            # holds top(i), so idx = searchsorted(tops, n, 'left') is the smallest i with
            # tops[i] >= n, i.e. idx = k+1, so k = idx-1 (BUG FIXED 2026-07-25: this used
            # to use idx directly as k, which is off by one -- computes D*(k+2)^d instead
            # of the Lean statement's D*(k+1)^d, a systematically looser bound than the
            # theory actually claims, worst at small k. n=4 is Lean's own explicit base
            # case -- not literally covered by any (top k, top(k+1)] -- clamped to k=0
            # here, which is a safe/permissive treatment since n=4's witness (2) is far
            # under any k=0 bound anyway).
            # MEMORY FIX 2026-07-25: original version used int64/float64 throughout,
            # creating several ~800MB temporaries per 100M-n chunk (idx, k_idx, two
            # float64 casts, the power, the product...) -- fine for one instance alone,
            # but 12 instances hitting this section around the same time under
            # witness_orchestrator.py pushed aggregate peak memory past what the machine
            # had and got SIGTERM'd (the WSL "Terminated" with no traceback, same
            # symptom as the earlier 82 GiB bug, different cause this time). k only
            # ever needs to represent a cascade step index (tiny, at most a few hundred
            # even for astronomically larger targets) and the bound values here are
            # small (<< 2^24, float32-exact) -- int32/float32 halves every temporary in
            # this block with no precision loss for what's actually being compared.
            idx = np.searchsorted(step_boundaries, n_vals, side="left")
            k_idx = np.maximum(0, idx - 1).astype(np.int32)
            bound = (np.float32(STEPBOUND_D)
                     * (k_idx.astype(np.float32) + np.float32(1.0)) ** np.float32(STEPBOUND_d))
            violates = witness.astype(np.float32) > bound
            if violates.any():
                vi = np.nonzero(violates)[0][0]
                print(f"[main] !!!! WitnessStepBound VIOLATION (D={STEPBOUND_D}, "
                      f"d={STEPBOUND_d}) at n={int(n_vals[vi]):,}: witness="
                      f"{int(witness[vi])}, cascade step k={int(k_idx[vi])}, "
                      f"ceiling D*(k+1)^d={bound[vi]:.1f} -- STOPPING.", flush=True)
                ckpt["cumulative_seconds"] += time.time() - run_start_time
                save_checkpoint(args.checkpoint, ckpt)
                sys.exit(1)

            ratio = (witness.astype(np.float64) / bound).max()
            ckpt["max_ratio_to_bound"] = max(ckpt["max_ratio_to_bound"], float(ratio))

            ckpt["n_checked"] += len(n_vals)
            ckpt["n_with_witness"] += len(n_vals)
            ckpt["sum_witness"] += int(witness.sum())
            mn = int(witness.min())
            mx = int(witness.max())
            ckpt["min_witness"] = mn if ckpt["min_witness"] is None else min(ckpt["min_witness"], mn)
            ckpt["max_witness"] = max(ckpt["max_witness"], mx)
            ckpt["chunks_done"] += 1
            ckpt["next_n"] = n_hi + 2
            ckpt["cumulative_seconds"] += chunk_elapsed
            save_checkpoint(args.checkpoint, ckpt)

            remaining = max(0, target - ckpt["next_n"])
            rate_n_per_s = len(n_vals) / chunk_elapsed if chunk_elapsed > 0 else 0
            eta_s = remaining / rate_n_per_s if rate_n_per_s > 0 else 0.0
            # BUG FIXED 2026-07-25 (found via witness_dispatch_status.py showing
            # nonsense-looking-but-actually-self-consistent percentages like 66.67% for
            # an instance that had done ZERO chunks): this used to be
            # 100*next_n/target, which is only a sane "how far along" measure when
            # start is near zero relative to target (true for the very first,
            # undivided orchestrator run). Once witness_dispatch.py splits the range
            # into instances whose OWN start is a large fraction of their OWN target
            # (e.g. instance 2 of 8 starts at ~1/8 of the whole march and ends at
            # ~2/8), that formula reports "progress" that's really just "how far this
            # slice's start already was into the target" -- 100% wrong as a progress
            # indicator, even though every number it displays is individually
            # correct. Progress must be measured over THIS run's own span.
            span = max(1, target - ckpt["start"])
            pct = min(100.0, 100 * (ckpt["next_n"] - ckpt["start"]) / span)
            print(f"[main] chunk {ckpt['chunks_done']:,}: n up to {n_hi:,} "
                  f"({pct:.6f}% of target), {chunk_elapsed:.1f}s, {rate_n_per_s:,.0f} n/s, "
                  f"max witness/ceiling={ratio:.4f}, "
                  f"ETA ~{fmt_secs(eta_s)}, "
                  f"cumulative time so far {fmt_secs(ckpt['cumulative_seconds'])}",
                  flush=True)

    except KeyboardInterrupt:
        ckpt["cumulative_seconds"] += time.time() - run_start_time
        save_checkpoint(args.checkpoint, ckpt)
        print(f"\n[main] interrupted -- checkpoint saved, next_n={ckpt['next_n']:,}, "
              f"cumulative time so far {fmt_secs(ckpt['cumulative_seconds'])}. "
              f"Run the same command to resume.", flush=True)
        return

    mean_w = ckpt["sum_witness"] / ckpt["n_with_witness"] if ckpt["n_with_witness"] else float("nan")
    print("=" * 78, flush=True)
    print(f"[main] DONE -- verified every even n in [{ckpt['start']:,}, "
          f"{target:,}]", flush=True)
    print(f"  n checked: {ckpt['n_checked']:,}", flush=True)
    print(f"  min/max/mean witness: {ckpt['min_witness']} / {ckpt['max_witness']} / "
          f"{mean_w:.2f}", flush=True)
    print(f"  max witness/D(k+1)^d ratio over the whole run: "
          f"{ckpt['max_ratio_to_bound']:.4f} (< 1.0 = no n even came close to "
          f"violating the ceiling)", flush=True)
    print(f"  TOTAL COMPUTE TIME (sum of all runs): "
          f"{fmt_secs(ckpt['cumulative_seconds'])}", flush=True)
    print("=" * 78, flush=True)


if __name__ == "__main__":
    main()
