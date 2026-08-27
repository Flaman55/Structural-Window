"""
bench_disk_primes.py -- one-off benchmark, run locally in WSL (not in a remote sandbox --
sandbox mount latency to H: makes this measurement meaningless there, confirmed: a random-
access memmap+searchsorted call came back ~425ms, and loading one ~1.2GB file sequentially
timed out past 45s in the sandbox, both almost certainly a network-mount artifact rather
than real disk speed).

Point PRIME_FILE at one of the files in H:\Prime_Storage\STORAGE_BIG\Range_0\
(default below picks the first ~3.3e9 chunk, adjust the WSL path if your mount differs from
/mnt/h/...).

What this measures, and why it matters for witness_scan5_segmented.py:
  1. Sequential full-file load time (np.fromfile) -- this cost is paid ONCE per ~3.3e9-wide
     chunk and amortizes over ~1650 witness-scan segments (segment_size=2_000_000) that fall
     inside it, so even a slow-ish load is fine if it's a few seconds.
  2. Per-window sieve construction from the in-RAM prime array (searchsorted + boolean fill)
     vs. the CURRENT approach (trial division against base_primes, numpy-vectorized) already
     used in witness_scan5_segmented.py -- this is the actual per-segment cost that matters
     at scale (repeated ~1650 times per file, millions of times total at N=6e12).

If (2) is meaningfully faster on your real hardware, it's worth building witness_scan6
around "load one 1GB chunk per worker, process all its segments in RAM, move to next file" --
that removes essentially all sieve-construction CPU cost AND raises the ceiling from
whatever N=1e11-ish pure computation could reach in a reasonable time, up to N=6e12 (the
full range your storage already covers), for free.
"""
import time
import numpy as np

PRIME_FILE = "/mnt/h/Prime_Storage/STORAGE_BIG/Range_0/Base_1GB_0_3300000000.bin"
WITNESS_CAP = 200_000
SEGMENT_SIZE = 2_000_000
N_TRIALS = 200


def primes_upto_trial(limit):
    s = np.ones(limit + 1, dtype=bool)
    s[:2] = False
    for i in range(2, int(limit ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.nonzero(s)[0].astype(np.int64)


def sieve_window_trial(lo, hi, base_primes):
    lo = max(lo, 2)
    size = hi - lo + 1
    window = np.ones(size, dtype=bool)
    for p in base_primes:
        if p * p > hi:
            break
        start = p * p if p * p >= lo else lo + ((p - lo % p) % p)
        if start < lo:
            start += p
        if start > hi:
            continue
        window[start - lo::p] = False
    return window


def sieve_window_inmem(lo, hi, primes_arr):
    # primes_arr MUST be int64, not uint64 -- searchsorted on a uint64 array compared
    # against a plain Python int falls into an extremely slow numpy fallback path
    # (confirmed: ~370ms/call vs ~0.002ms/call on synthetic data, a 130,000x difference).
    # Values here max out at 6e12, safely inside int64's ~9.2e18 range, so this cast is
    # lossless -- it's not a disk/IO issue at all, purely a numpy dtype pitfall.
    lo = max(lo, 2)
    i0 = np.searchsorted(primes_arr, lo, side="left")
    i1 = np.searchsorted(primes_arr, hi, side="right")
    window = np.zeros(hi - lo + 1, dtype=bool)
    window[primes_arr[i0:i1] - lo] = True
    return window


def main():
    print(f"Loading {PRIME_FILE} ...")
    t0 = time.time()
    primes_full = np.fromfile(PRIME_FILE, dtype="<u8").astype(np.int64)
    t_load = time.time() - t0
    n_segments_covered = int(primes_full[-1] // SEGMENT_SIZE)
    print(f"  loaded in {t_load:.2f}s -- {len(primes_full):,} primes, "
          f"{primes_full.nbytes/1e6:.0f} MB, covers ~{n_segments_covered:,} segments "
          f"of size {SEGMENT_SIZE:,}")
    print(f"  amortized load cost per segment: {t_load/n_segments_covered*1000:.4f} ms")

    seg_lo = 1_000_000_000
    seg_hi = seg_lo + SEGMENT_SIZE
    win_lo = seg_lo - WITNESS_CAP
    win_hi = seg_hi

    _ = sieve_window_inmem(win_lo, win_hi, primes_full)
    t0 = time.time()
    for _ in range(N_TRIALS):
        w_inmem = sieve_window_inmem(win_lo, win_hi, primes_full)
    t_inmem = (time.time() - t0) / N_TRIALS
    print(f"\nin-RAM searchsorted sieve_window: {t_inmem*1000:.4f} ms/call "
          f"(avg of {N_TRIALS})")

    print("Building base_primes for trial-division comparison ...")
    base_bound = max(int((2 * 2_000_000_000) ** 0.5) + 10, WITNESS_CAP)
    base_primes = primes_upto_trial(base_bound)
    _ = sieve_window_trial(win_lo, win_hi, base_primes)
    t0 = time.time()
    for _ in range(N_TRIALS):
        w_trial = sieve_window_trial(win_lo, win_hi, base_primes)
    t_trial = (time.time() - t0) / N_TRIALS
    print(f"numpy trial-division sieve_window (current approach): {t_trial*1000:.4f} ms/call "
          f"(avg of {N_TRIALS})")

    print(f"\nresults match: {np.array_equal(w_inmem, w_trial)}")
    print(f"speedup from disk-backed primes (once file is loaded): {t_trial/t_inmem:.1f}x")
    print(f"\nverdict: {'WORTH building witness_scan6 around this' if t_trial/t_inmem > 2 else 'marginal -- probably not worth the rewrite'}")


if __name__ == "__main__":
    main()
