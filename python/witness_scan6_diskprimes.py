"""
witness_scan6_diskprimes.py -- witness_scan5_segmented.py's measurement, rebuilt to source
primality directly from primesieve instead of computing a local trial-division sieve or
(2026-07-25..2026-08-06) reading from a precomputed disk warehouse.

HISTORY: originally (2026-07-25) read from the prime warehouse (H:\\Prime_Storage\\
STORAGE_BIG\\Range_0\\, 1819 files, raw sorted uint64 primes, contiguous
coverage [0, ~6.0027e12]) via memmap'd binary search -- confirmed on the user's own
hardware (Samsung 990 EVO Plus, benchmarked via bench_disk_primes.py, 2026-07-25) to be
32.9x faster per window than numpy trial division (0.14ms vs 4.6ms per window) at the
time. That warehouse has since been deleted (2026-08-06) -- the sibling "Prime
Storage" project moved to on-the-fly primesieve generation and reached performance high
enough that pre-generating and storing a multi-terabyte prime warehouse is no longer
worth it for any consumer, this script included. Window primes are now fetched directly
from libprimesieve per chunk (see sieve_window()/prime_source_primesieve.py) -- same
output shape as before (sorted int64 array / boolean is-prime window), zero disk I/O,
zero warehouse dependency, and no more coverage ceiling at ~6e12 (--n can go arbitrarily
higher, at the cost of proportionally more primesieve calls).

WHY THIS MATTERS MORE THAN A RAW SPEEDUP NUMBER: witness_scan5's trial-division sieve
cost per window scales with the number of base primes up to sqrt(local window's upper
bound), which grows (slowly, but nonzero) as N grows into the hundreds of billions and
trillions. Direct primesieve generation of just the needed window is close to flat
per-window cost regardless of N (no growing base to carry around, no growing per-window
trial-division cost) -- so this version keeps the same qualitative advantage the
disk-backed version had over v5, without needing a warehouse to get it.

ARCHITECTURE
--------------------------------------------------------------------------------------
- sieve_window(lo, hi): boolean is-prime array over [win_lo, hi], primes fetched directly
  from primesieve for exactly that window. Replaces the old FileIndex/PrimeStore/
  memmap+binary-search machinery entirely -- no file index, no LRU cache, no madvise.
- next_anchor(anchor): largest prime <= 2*anchor, via a small primesieve window ending at
  2*anchor (generous margin over any plausible prime gap at these scales) -- replaces
  next_anchor_disk's file-boundary-aware disk lookup.
- Work unit = one fixed-width chunk (--chunk-width, default DEFAULT_CHUNK_WIDTH below).
  Each worker call processes ALL of its internal SEGMENT_SIZE-sized mini-segments before
  returning -- mirroring witness_scan5_segmented.py's reduction pattern exactly (pass1
  aggregates per-cascade-step mean log-witness and discards raw data immediately; pass2
  recomputes witnesses again, fused with the CRT-exclusion correlation reduction) so only
  small per-chunk reduced statistics ever cross the worker/main-process boundary -- same
  memory-bounded design as v5.

Usage: `python witness_scan6_diskprimes.py --n 6000000000000 --workers 24`, or run with
no args for interactive prompts. Correctness check performed before the original 2026-07-25
handoff: run at small N against witness_scan5_segmented.py/witness_scan4_parallel.py at the
same N -- r values must match to displayed precision; see chat log / commit message for
the actual comparison numbers. Not independently re-verified after the 2026-08-06
primesieve conversion beyond py_compile + a small end-to-end smoke run, since sieve_window()
is exercised identically (and independently verified) in witness_verify_stepbound.py and
witness_verify_warehouse.py.
"""
import argparse
import math
import os
import pickle
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from multiprocessing import get_context

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import prime_source_primesieve  # noqa: E402

# Off OneDrive on purpose: checkpoints are saved after every single work unit, and an
# OneDrive-synced folder (F:\...) transiently locks the file right after each write while
# syncing, which can turn into a PermissionError on os.replace mid-run (see the retry loop
# in save_checkpoint). A plain local directory has no such lock contention. The filename
# itself is always auto-derived from --n (see main()), so you never have to track which
# file goes with which run -- rerunning with the same --n always finds the right one.
DEFAULT_CKPT_DIR = os.environ.get(
    "WITNESS_SCAN6_CKPT_DIR",
    os.path.join(os.path.expanduser("~"), ".witness_scan6_ckpt"),
)
WITNESS_CAP = 200_000
EMPIRICAL_CANDIDATE_COUNT = 60
SET_SIZES = [4, 8, 11, 15, 19, 25, 32, 40]
MINI_SEGMENT_SIZE = 2_000_000  # internal chunking within one work unit (memory knob)
DEFAULT_CHUNK_WIDTH = 12_000_000  # width of one work unit -- replaces the old
                                   # "1/6th of a ~3.3e9-wide warehouse file" granularity


# ---------------------------------------------------------------------------------------
# window primes, direct from primesieve -- replaces FileIndex/PrimeStore/
# sieve_window_disk/_madvise_dontneed entirely (no cache/eviction machinery needed, since
# primesieve generates a window's primes fast enough to just call it fresh each time).
# ---------------------------------------------------------------------------------------
def sieve_window(lo, hi):
    """Same contract as witness_scan5_segmented.sieve_window: returns (bool array, win_lo)."""
    win_lo = max(lo, 2)
    primes = prime_source_primesieve.generate_primes(win_lo, hi)
    window = np.zeros(hi - win_lo + 1, dtype=bool)
    window[primes - win_lo] = True
    return window, win_lo


# ---------------------------------------------------------------------------------------
# cascade construction -- next_anchor now queries primesieve for a small window ending at
# 2*anchor instead of doing a disk range-search. Still cheap: ~45 steps total even at
# N=6e12, and each step is a single small primesieve call regardless of anchor's size.
# ---------------------------------------------------------------------------------------
def next_anchor(anchor):
    target = 2 * anchor
    window_width = 2_000_000  # generous margin over any plausible prime gap here
    lo = max(2, target - window_width)
    primes = prime_source_primesieve.generate_primes(lo, target)
    if len(primes) == 0:
        raise RuntimeError(f"no prime found in [{lo},{target}] -- widen "
                            f"window_width in next_anchor()")
    return int(primes[-1])


def cascade_steps_to(limit):
    steps = []
    anchor = 2
    k = 0
    while True:
        top = 2 * anchor
        steps.append((k, anchor, top))
        if top > limit:
            break
        anchor = next_anchor(anchor)
        k += 1
    return steps


def make_chunks(n_lo, n_hi, chunk_width):
    """Fixed-width work units clipped to [n_lo, n_hi] and to even n -- replaces the old
    make_file_chunks(), which subdivided each warehouse file's span into
    subchunks_per_file pieces; there are no files anymore, so chunking is just by width."""
    chunks = []
    lo = n_lo if n_lo % 2 == 0 else n_lo + 1
    while lo <= n_hi:
        hi = min(n_hi, lo + chunk_width - 1)
        if hi % 2 != 0:
            hi -= 1
        if hi < lo:
            break
        chunks.append((lo, hi))
        lo = hi + 2
    return chunks


# ---------------------------------------------------------------------------------------
# per-worker state + witness search (same numpy vectorization as v5/the original disk
# version, sourced from primesieve instead of a memmap'd file)
# ---------------------------------------------------------------------------------------
_W: dict = {}


def _init_worker(cp_list, all_moduli, cp_mods_matrix, step_boundaries):
    _W["small_primes"] = prime_source_primesieve.generate_primes(2, WITNESS_CAP)
    _W["cp_list"] = cp_list
    _W["all_moduli"] = all_moduli
    _W["cp_mods_matrix"] = cp_mods_matrix
    _W["step_boundaries"] = step_boundaries


def _step_indices_for(n_vals, step_boundaries):
    return np.searchsorted(step_boundaries, n_vals, side="left")


def _iter_witnesses_chunk(chunk_lo, chunk_hi):
    """Least-witness search over a work-unit chunk, YIELDING one (n_vals, witness) pair
    per MINI_SEGMENT_SIZE-sized piece instead of returning one giant concatenated array
    (see the original 2026-07-25 MemoryError fix in this function's history -- callers
    must never materialize a whole chunk's n_vals/witness at once, see worker_pass2's
    (n_vals, all_moduli) broadcast)."""
    small_primes = _W["small_primes"]

    cur = chunk_lo
    while cur <= chunk_hi:
        seg_hi = min(chunk_hi, cur + MINI_SEGMENT_SIZE - 2)
        is_prime_local, win_lo = sieve_window(cur - WITNESS_CAP, seg_hi)

        n_vals = np.arange(cur, seg_hi + 1, 2)
        witness = np.zeros(len(n_vals), dtype=np.int64)
        unsolved = np.ones(len(n_vals), dtype=bool)
        for p in small_primes.tolist():
            if p > seg_hi // 2:
                break
            if not unsolved.any():
                break
            idx = np.nonzero(unsolved)[0]
            n_sub = n_vals[idx]
            cand = n_sub - p
            valid = cand >= p
            ok = np.zeros(len(idx), dtype=bool)
            if valid.any():
                ok[valid] = is_prime_local[cand[valid] - win_lo]
            found = idx[ok]
            if len(found):
                witness[found] = p
                unsolved[found] = False

        if unsolved.any():
            n_missed = n_vals[unsolved]
            print(f"[worker] !! {unsolved.sum()} n without witness <= {WITNESS_CAP} in "
                  f"[{cur},{seg_hi}], e.g. n={n_missed[0]} -- raise WITNESS_CAP.", flush=True)

        yield n_vals, witness
        cur = seg_hi + 2


def worker_pass1(chunk):
    chunk_lo, chunk_hi = chunk
    step_boundaries = _W["step_boundaries"]
    nsteps = len(step_boundaries)

    sum_log = np.zeros(nsteps)
    count = np.zeros(nsteps, dtype=np.int64)
    max_w = np.zeros(nsteps, dtype=np.int64)
    argmax_n = np.zeros(nsteps, dtype=np.int64)

    for n_vals, witness in _iter_witnesses_chunk(chunk_lo, chunk_hi):
        k_idx = _step_indices_for(n_vals, step_boundaries)
        have_w = witness > 0

        log_w = np.where(have_w, np.log(np.maximum(witness, 1)), 0.0)
        np.add.at(sum_log, k_idx, np.where(have_w, log_w, 0.0))
        np.add.at(count, k_idx, have_w)

        for k in np.unique(k_idx):
            mask = k_idx == k
            w_sub = witness[mask]
            if w_sub.max() == 0:
                continue
            j = np.argmax(w_sub)
            if w_sub[j] > max_w[k]:
                max_w[k] = w_sub[j]
                argmax_n[k] = n_vals[mask][j]

    return sum_log, count, max_w, argmax_n


def worker_pass2(args):
    chunk, step_mean_log = args
    chunk_lo, chunk_hi = chunk
    step_boundaries = _W["step_boundaries"]
    cp_list = _W["cp_list"]
    all_moduli = _W["all_moduli"]
    cp_mods_matrix = _W["cp_mods_matrix"]
    nmoduli = len(all_moduli)
    ncand = len(cp_list)
    nsets = len(SET_SIZES)

    acc = [[0.0, 0.0, 0.0, 0.0, 0.0] for _ in range(nsets)]
    dsum = [0.0] * nsets
    npts_total = 0

    for n_vals, witness in _iter_witnesses_chunk(chunk_lo, chunk_hi):
        have_w = witness > 0
        n_vals = n_vals[have_w]
        witness = witness[have_w]
        if len(n_vals) == 0:
            continue

        k_idx = _step_indices_for(n_vals, step_boundaries)
        resid = np.log(witness) - step_mean_log[k_idx]

        # bounded by MINI_SEGMENT_SIZE (a few million), not a whole large chunk -- this
        # shape used to be (chunk_size, 40), which is what blew up to 82 GiB in the
        # original 2026-07-25 bug (see _iter_witnesses_chunk's docstring).
        nmods = (n_vals[:, None] % all_moduli[None, :]).astype(np.uint8)

        first_excl = np.full((len(n_vals), ncand), nmoduli, dtype=np.int16)
        for ci in range(ncand):
            match = nmods == cp_mods_matrix[ci][None, :]
            has = match.any(axis=1)
            fe = np.argmax(match, axis=1)
            first_excl[has, ci] = fe[has]

        npts_total += len(n_vals)
        for si, k_size in enumerate(SET_SIZES):
            survive = (first_excl >= k_size).sum(axis=1)
            da = survive / ncand
            dsum[si] += float(da.sum())
            # da==0 (all candidates excluded) gets lda=0.0 as a neutral sentinel, matching
            # witness_scan4_parallel.py/witness_scan5_segmented.py exactly -- an
            # epsilon-log fill here silently injects large spurious outliers at large
            # k_size (this is the exact bug caught and fixed earlier, see the comment
            # further down in this file's history / commit log).
            lda = np.where(da > 0, np.log(np.where(da > 0, da, 1.0)), 0.0)
            a = acc[si]
            a[0] += float(lda.sum()); a[1] += float(resid.sum())
            a[2] += float((lda * lda).sum()); a[3] += float((resid * resid).sum())
            a[4] += float((lda * resid).sum())

    return acc, dsum, npts_total


def pearson_from_acc(a, n):
    if n == 0:
        return float("nan")
    sx, sy, sxx, syy, sxy = a
    mx, my = sx / n, sy / n
    cov = sxy / n - mx * my
    vx = sxx / n - mx * mx
    vy = syy / n - my * my
    return cov / math.sqrt(vx * vy) if vx > 0 and vy > 0 else float("nan")


def _parse_int(raw, default):
    raw = raw.strip().replace("_", "").replace(",", "")
    return int(raw) if raw else default


# ---------------------------------------------------------------------------------------
# checkpointing -- at large N a run can plausibly take days, and primesieve generation
# only accelerates the sieve-window-construction step, not the witness search or CRT
# correlation themselves, so total wall time still scales close to linearly with N (a
# calibration run is the way to get a real number, see the run's own printed ETA). A
# multi-day job with zero resume capability is a real risk (WSL restart, sleep, power
# loss), so: after every completed chunk, atomically persist (temp file + os.replace,
# so a crash mid-write never corrupts the checkpoint) which chunks are done and the
# running reduced totals (small -- same per-chunk reduction principle as everywhere else
# in this project's witness scripts, so checkpoint files stay tiny regardless of N).
# Rerunning the exact same command after an interruption picks up where it left off.
# ---------------------------------------------------------------------------------------
def load_checkpoint(path):
    if os.path.exists(path):
        with open(path, "rb") as f:
            return pickle.load(f)
    return None


def save_checkpoint(path, state, retries=6, base_delay=0.3):
    # OneDrive-synced drives (F:\...) transiently lock a file right after it's
    # written while the sync client hashes/uploads it; os.replace() can then hit
    # PermissionError even though nothing in this process is holding the file.
    # Retried with exponential backoff (0.3,0.6,1.2,2.4,4.8,9.6s -- ~19s worst
    # case) before giving up for real, so a multi-hour run doesn't die on a
    # transient sync-lock. Purely defensive: the write logic itself is unchanged.
    tmp = path + ".tmp"
    with open(tmp, "wb") as f:
        pickle.dump(state, f)
    for attempt in range(retries):
        try:
            os.replace(tmp, path)
            return
        except PermissionError:
            if attempt == retries - 1:
                raise
            time.sleep(base_delay * (2 ** attempt))


def main():
    default_workers = os.cpu_count() or 4

    if len(sys.argv) > 1:
        ap = argparse.ArgumentParser()
        ap.add_argument("--n", type=int, required=True, help="maximum N (even n up to N)")
        ap.add_argument("--workers", type=int, default=default_workers)
        ap.add_argument("--out", type=str, default="witness_stats_summary6.txt")
        ap.add_argument("--step-csv", type=str, default="witness_by_step6.csv")
        ap.add_argument("--checkpoint-dir", type=str, default=DEFAULT_CKPT_DIR,
                         help=f"folder for the auto-named checkpoint (default: "
                              f"{DEFAULT_CKPT_DIR}, off OneDrive on purpose -- see "
                              f"save_checkpoint's retry comment). The filename itself is "
                              f"always derived from --n, you never have to track it.")
        ap.add_argument("--checkpoint", type=str, default=None,
                         help="explicit full path, overrides --checkpoint-dir entirely -- "
                              "only needed if you want to manage the file yourself; normally "
                              "leave unset and just rerun with the same --n to resume.")
        ap.add_argument("--chunk-width", type=int, default=DEFAULT_CHUNK_WIDTH,
                         help="width of one work unit (default "
                              f"{DEFAULT_CHUNK_WIDTH:,}) -- finer granularity means more "
                              "frequent checkpointing; raise if checkpoint overhead "
                              "matters more than responsiveness at your machine")
        args = ap.parse_args()
        N, workers = args.n, args.workers
        out_path, step_csv_path = args.out, args.step_csv
        os.makedirs(args.checkpoint_dir, exist_ok=True)
        ckpt_path = args.checkpoint or os.path.join(args.checkpoint_dir, f"witness_scan6_N{N}.ckpt")
        chunk_width = args.chunk_width
    else:
        N = _parse_int(input("N: "), 6_000_000_000_000)
        workers = _parse_int(
            input(f"workers (Enter for default {default_workers}, detected cores): "),
            default_workers)
        out_path = "witness_stats_summary6.txt"
        step_csv_path = "witness_by_step6.csv"
        os.makedirs(DEFAULT_CKPT_DIR, exist_ok=True)
        ckpt_path = os.path.join(DEFAULT_CKPT_DIR, f"witness_scan6_N{N}.ckpt")
        chunk_width = DEFAULT_CHUNK_WIDTH

    print(f"[main] N={N:,}, workers={workers}, base via primesieve (no disk "
          f"warehouse)", flush=True)
    t_start = time.time()

    print("[main] building cascade ...", flush=True)
    steps = cascade_steps_to(N)
    step_boundaries = np.array([top for _, _, top in steps], dtype=np.int64)
    anchors_preview = [a for _, a, _ in steps[:6]]
    anchors_tail = [a for _, a, _ in steps[-3:]]
    print(f"[main]   {len(steps)} cascade steps, anchors {anchors_preview}...{anchors_tail}",
          flush=True)

    odd_primes_all = prime_source_primesieve.generate_primes(3, 400)  # plenty for 40 moduli + margin
    cp_list = prime_source_primesieve.generate_primes(3, WITNESS_CAP)[:EMPIRICAL_CANDIDATE_COUNT]
    all_moduli = odd_primes_all[:max(SET_SIZES)]
    print(f"[main] ALL_MODULI ({len(all_moduli)}): {all_moduli.tolist()}", flush=True)
    cp_mods_matrix = (cp_list[:, None] % all_moduli[None, :]).astype(np.uint8)

    chunks = make_chunks(4, N, chunk_width)
    print(f"[main] {len(chunks)} work units (chunk_width={chunk_width:,}).", flush=True)

    nsteps = len(steps)
    nsets = len(SET_SIZES)

    # Fingerprint of THIS run's shape (N, how many work units, how many cascade steps).
    # A checkpoint saved under a different --n (e.g. an earlier small smoke-test reusing
    # a --checkpoint path/typo) has a totally different chunk set and step count; silently
    # "resuming" from it would apply that run's pass1_complete=True (valid for its own tiny
    # chunk set) to THIS run's much larger chunk set, skipping real pass1 work entirely and
    # producing garbage. Old checkpoints (pre-fingerprint) have no "run_fingerprint" key --
    # those are trusted as before (no way to check retroactively), but from here on every
    # checkpoint carries its fingerprint so a mismatch is caught, not silently eaten.
    run_fingerprint = (N, len(chunks), nsteps)

    ckpt = load_checkpoint(ckpt_path)
    if ckpt is not None:
        ckpt_fp = ckpt.get("run_fingerprint")
        if ckpt_fp is not None and ckpt_fp != run_fingerprint:
            print(f"[main] ERROR: {ckpt_path} was saved for a DIFFERENT run "
                  f"(saved N/chunks/steps={ckpt_fp}, current={run_fingerprint}). "
                  f"This usually means --n changed with the same --checkpoint (or "
                  f"vice versa) -- resuming from this file would give WRONG results (e.g. "
                  f"pass1_complete from a small range would be accepted for this large "
                  f"one, and pass1 would never actually get computed). Pass a different "
                  f"--checkpoint, or delete this file if you really want to start THIS "
                  f"range from scratch.",
                  flush=True)
            sys.exit(1)
        print(f"[main] Resuming from checkpoint {ckpt_path}: "
              f"pass1 {len(ckpt['pass1_done'])}/{len(chunks)} chunks done"
              + (", pass1 complete" if ckpt.get("pass1_complete") else "")
              + (f", pass2 {len(ckpt['pass2_done'])}/{len(chunks)} chunks done"
                 if ckpt.get("pass1_complete") else ""), flush=True)
        if ckpt_fp is None:
            print(f"[main] (checkpoint predates the fingerprint -- trusting it blindly "
                  f"this once, but will save a fingerprint from now on)", flush=True)
    else:
        ckpt = {
            "pass1_done": set(), "pass1_sum_log": np.zeros(nsteps),
            "pass1_count": np.zeros(nsteps, dtype=np.int64),
            "pass1_max_w": np.zeros(nsteps, dtype=np.int64),
            "pass1_argmax_n": np.zeros(nsteps, dtype=np.int64),
            "pass1_complete": False, "step_mean_log": None,
            "pass2_done": set(),
            "pass2_acc": [[0.0, 0.0, 0.0, 0.0, 0.0] for _ in range(nsets)],
            "pass2_dsum": [0.0] * nsets, "pass2_npts": 0,
        }
    ckpt["run_fingerprint"] = run_fingerprint

    already_done = (ckpt.get("pass1_complete") and len(ckpt["pass2_done"]) >= len(chunks))
    if already_done:
        print(f"[main] This range (N={N:,}) is already FULLY computed in this checkpoint "
              f"-- nothing left to add, writing results from the saved state right away.",
              flush=True)

    ctx = get_context("spawn")

    with ProcessPoolExecutor(
        max_workers=workers, mp_context=ctx, initializer=_init_worker,
        initargs=(cp_list, all_moduli, cp_mods_matrix, step_boundaries),
    ) as pool:
        if not ckpt["pass1_complete"]:
            remaining = [c for c in chunks if c not in ckpt["pass1_done"]]
            print(f"[main] Pass 1/2 -- {len(remaining)}/{len(chunks)} work units remaining "
                  f"on {workers} workers ...", flush=True)
            t0 = time.time()
            done = len(ckpt["pass1_done"])
            # as_completed, NOT pool.map (2026-07-25 fix): map() yields results in
            # SUBMISSION order, so one slow chunk blocks every already-finished result
            # behind it from ever reaching save_checkpoint -- from the checkpoint's (and
            # the external monitor's) point of view this is indistinguishable from a full
            # hang, even though up to (workers-1) other chunks may already be done and
            # just sitting there unreported. as_completed() saves each result the instant
            # ANY worker finishes, regardless of submission order.
            futures = {pool.submit(worker_pass1, c): c for c in remaining}
            for fut in as_completed(futures):
                chunk = futures[fut]
                sum_log, count, max_w, argmax_n = fut.result()
                ckpt["pass1_sum_log"] += sum_log
                ckpt["pass1_count"] += count
                for k in range(nsteps):
                    if max_w[k] > ckpt["pass1_max_w"][k]:
                        ckpt["pass1_max_w"][k] = max_w[k]
                        ckpt["pass1_argmax_n"][k] = argmax_n[k]
                ckpt["pass1_done"].add(chunk)
                done += 1
                save_checkpoint(ckpt_path, ckpt)
                if done % max(1, len(chunks) // 20) == 0:
                    elapsed = time.time() - t0
                    print(f"[main]   pass1 {done}/{len(chunks)} chunks "
                          f"({elapsed:.1f}s elapsed this run)", flush=True)
            ckpt["pass1_complete"] = True
            ckpt["step_mean_log"] = np.where(
                ckpt["pass1_count"] > 0,
                ckpt["pass1_sum_log"] / np.maximum(ckpt["pass1_count"], 1), 0.0)
            save_checkpoint(ckpt_path, ckpt)
            print(f"[main] Pass 1 complete ({time.time() - t0:.1f}s this run).", flush=True)
        else:
            print("[main] Pass 1 already complete (from checkpoint).", flush=True)

        step_mean_log = ckpt["step_mean_log"]

        remaining2 = [c for c in chunks if c not in ckpt["pass2_done"]]
        print(f"[main] Pass 2/2 -- {len(remaining2)}/{len(chunks)} work units remaining ...",
              flush=True)
        t0 = time.time()
        done = len(ckpt["pass2_done"])
        # Same as_completed fix as pass1 -- see comment there.
        futures2 = {pool.submit(worker_pass2, (chunk, step_mean_log)): chunk
                    for chunk in remaining2}
        for fut in as_completed(futures2):
            chunk = futures2[fut]
            acc, dsum, npts = fut.result()
            for si in range(nsets):
                for j in range(5):
                    ckpt["pass2_acc"][si][j] += acc[si][j]
                ckpt["pass2_dsum"][si] += dsum[si]
            ckpt["pass2_npts"] += npts
            ckpt["pass2_done"].add(chunk)
            done += 1
            save_checkpoint(ckpt_path, ckpt)
            if done % max(1, len(chunks) // 20) == 0:
                print(f"[main]   pass2 {done}/{len(chunks)} chunks "
                      f"({time.time() - t0:.1f}s this run)", flush=True)
        print(f"[main] Pass 2 complete ({time.time() - t0:.1f}s this run).", flush=True)

    total_sum_log = ckpt["pass1_sum_log"]
    total_count = ckpt["pass1_count"]
    total_max_w = ckpt["pass1_max_w"]
    total_argmax_n = ckpt["pass1_argmax_n"]
    total_acc = ckpt["pass2_acc"]
    total_dsum = ckpt["pass2_dsum"]
    total_npts = ckpt["pass2_npts"]

    with open(step_csv_path, "w") as f:
        f.write("k,anchor_k,top_k,top_k1,n_count,max_witness,argmax_n,mean_witness\n")
        for k, anchor_k, top_k in steps:
            if k + 1 >= len(steps):
                break
            top_k1 = steps[k + 1][2]
            if total_count[k] == 0:
                continue
            mean_w = math.exp(step_mean_log[k])
            f.write(f"{k},{anchor_k},{top_k},{top_k1},{total_count[k]},{total_max_w[k]},"
                    f"{total_argmax_n[k]},{mean_w:.4f}\n")
    print(f"[main] Wrote {step_csv_path}", flush=True)

    with open(out_path, "w") as f:
        def w(line=""):
            print(line)
            f.write(line + "\n")
        w(f"witness_scan6_diskprimes.py summary -- N={N:,}, n_corr={total_npts:,}, "
          f"workers={workers}, base=primesieve (no disk warehouse), "
          f"total_time={time.time() - t_start:.1f}s")
        w(f"ALL_MODULI (up to {max(SET_SIZES)} elements): {all_moduli.tolist()}")
        w("=" * 78)
        w(f"{'set size':>18} | {'moduli (max L)':>15} | {'mean d_actual':>13} | {'r':>8}")
        for si, k_size in enumerate(SET_SIZES):
            r = pearson_from_acc(total_acc[si], total_npts)
            mean_d = total_dsum[si] / total_npts if total_npts else float("nan")
            max_L = int(all_moduli[k_size - 1])
            w(f"{k_size:>18} | {'<=' + str(max_L):>15} | {mean_d:>13.4f} | {r:>+8.4f}")
        w()
        w("-> compare with witness_stats_summary5.txt: r should match, for the shared")
        w("   N range, up to rounding error -- if not, a bug in this script.")

    print(f"\n[main] Wrote {out_path}, {step_csv_path}. "
          f"Total time {time.time() - t_start:.1f}s", flush=True)


if __name__ == "__main__":
    main()
