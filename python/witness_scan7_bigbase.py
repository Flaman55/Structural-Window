"""
witness_scan7_bigbase.py -- Goldbach witness search at arbitrary N, by CERTIFYING
primality via trial division against a primesieve-generated base, using the "drum"
BigInt-amortization trick (sieve_window_bigbase() below, ported from an earlier
factor-scanning tool in this codebase's history). Validated 2026-07-25 against sympy
ground truth (exact match) and against a bigint-overflow stress case (huge lo relative to
small anchor primes).

HISTORY: originally (2026-07-25) built to reach beyond the prime warehouse's own
disk-lookup coverage (N > ~6.0027e12) by trial-dividing against warehouse files as a
divisor base, since warehouse lookup only worked inside the warehouse's own stored range
(see witness_scan6_diskprimes.py). That distinction no longer applies -- the warehouse
has been deleted (2026-08-06), and every witness_* script (this one included) now sources
its base the same way, directly from primesieve, with no stored-coverage ceiling of any
kind (see prime_source_primesieve.py).

KEY PRACTICAL POINT (still true): the base needed is only primes up to sqrt(n_hi), not
some enormous fixed set. For N in the 1e13-1e16 range, sqrt(N) is a few million to a few
hundred million -- fast to generate directly via primesieve regardless of how large N
gets, since generation happens on demand rather than being capped by whatever coverage a
warehouse happened to have pre-built.

OUTPUT: aggregate counts only, no per-pair storage (Artur, 2026-07-25: "we don't need to
store the pairs anywhere, counting them is enough") -- how many even n were checked, how many
got a witness within WITNESS_CAP, min/max witness found, elapsed time, base size used.

Usage:
    python3 witness_scan7_bigbase.py --n-lo 6000000000000 --n-hi 6000001000000
    python3 witness_scan7_bigbase.py --n-lo 10000000000000 --n-hi 10000000200000
    python3 witness_scan7_bigbase.py --n-lo 6000000000000 --n-hi 6000001000000 --base-cap 1000000
        (force a smaller base than sqrt(n_hi) would need -- for a quick smoke test only;
        results are then only a PARTIAL certification and will say so.)
"""
import argparse
import math
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import prime_source_primesieve  # noqa: E402

WITNESS_CAP = 200_000
DRUM_SIZE = 2_000
INT64_SAFE = 1 << 62


# ---------------------------------------------------------------------------------------
# core sieve -- validated 2026-07-25 (sympy ground truth + bigint-overflow stress case),
# UNCHANGED by the 2026-08-06 primesieve conversion (only ever operates on an in-memory
# numpy array, regardless of how that array was populated).
# ---------------------------------------------------------------------------------------
def sieve_window_bigbase(lo, hi, prime_blocks_iter, alive=None):
    """alive[i] (for i in [0, hi-lo)) stays True iff no prime yielded by
    prime_blocks_iter divides lo+i. If the blocks cover every prime up to sqrt(hi), a
    surviving position is a CERTIFIED prime; if not, it only means 'no factor found
    among the primes tried' (partial certification)."""
    window_size = hi - lo
    if alive is None:
        alive = np.ones(window_size, dtype=bool)

    for block in prime_blocks_iter:
        block = np.asarray(block, dtype=np.int64)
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
                        # BUG FIXED 2026-07-25 (found while building witness_verify_
                        # stepbound.py's cascade construction, which sieves windows near
                        # tiny anchors): if the window's lo is <= one of the base primes,
                        # the first "multiple" found can be p itself, incorrectly
                        # flagging p as composite. Only a PROPER divisor makes a number
                        # composite -- skip to the next multiple.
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
                    off += p
                if off < window_size:
                    alive[off::p] = False

    return alive


def _parse_int(raw, default):
    raw = raw.strip().replace("_", "").replace(",", "")
    return int(raw) if raw else default


def main():
    if len(sys.argv) > 1:
        ap = argparse.ArgumentParser()
        ap.add_argument("--n-lo", type=int, required=True, help="lower bound of n (even)")
        ap.add_argument("--n-hi", type=int, required=True, help="upper bound of n (even)")
        ap.add_argument("--base-cap", type=int, default=None,
                         help="cap the base to primes <= this value (for quick smoke "
                              "tests only -- the result will only be a PARTIAL "
                              "certification if this is less than sqrt(n_hi) requires)")
        args = ap.parse_args()
        n_lo, n_hi = args.n_lo, args.n_hi
        base_cap = args.base_cap
    else:
        n_lo = _parse_int(input("n_lo: "), 6_000_000_000_000)
        n_hi = _parse_int(input("n_hi: "), n_lo + 1_000_000)
        base_cap = None

    if n_lo % 2 != 0:
        n_lo += 1
    if n_hi % 2 != 0:
        n_hi -= 1

    t_start = time.time()

    required_base_max = math.isqrt(n_hi) + 1
    partial = False
    if base_cap is not None and base_cap < required_base_max:
        base_max = base_cap
        partial = True
    else:
        base_max = required_base_max
    print(f"[main] n range [{n_lo:,}, {n_hi:,}], base required up to sqrt(n_hi)="
          f"{required_base_max:,}", flush=True)
    print(f"[main] generating base via primesieve up to {base_max:,} (no disk warehouse)"
          + ("  -- NOTE: base was MANUALLY capped (--base-cap), certification is "
             "PARTIAL" if partial else ""), flush=True)

    t_base = time.time()
    base = prime_source_primesieve.generate_primes_up_to(base_max)
    print(f"[main] base ready: {len(base):,} primes in "
          f"{time.time() - t_base:.1f}s", flush=True)

    window_lo = max(2, n_lo - WITNESS_CAP)
    window_hi = n_hi + 1  # exclusive
    window_size = window_hi - window_lo
    print(f"[main] sieve window: [{window_lo:,}, {window_hi:,})  ({window_size:,} positions, "
          f"{window_size / 8e6:.1f} MB as a bool array)", flush=True)

    t0 = time.time()
    alive = sieve_window_bigbase(window_lo, window_hi, [base])
    t_sieve = time.time() - t0
    print(f"[main] sieve ready in {t_sieve:.1f}s ({len(base):,} base "
          f"primes processed)", flush=True)

    small_primes = base[base <= WITNESS_CAP]

    n_vals = np.arange(n_lo, n_hi + 1, 2)
    n_total = len(n_vals)
    witness = np.zeros(n_total, dtype=np.int64)
    unsolved = np.ones(n_total, dtype=bool)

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

    n_with_witness = int((~unsolved).sum())
    n_missing = int(unsolved.sum())
    found_w = witness[witness > 0]
    total_time = time.time() - t_start

    print("=" * 78)
    print(f"n checked:             {n_total:,}")
    print(f"with a witness found:  {n_with_witness:,}"
          + (f"  (100.0%)" if n_missing == 0 else
             f"  ({100 * n_with_witness / n_total:.4f}%)"))
    if n_missing:
        first_missing = n_vals[unsolved][0]
        print(f"WITHOUT a witness <= {WITNESS_CAP:,}: {n_missing:,}  "
              f"(first such n: {first_missing:,}) -- raise WITNESS_CAP if "
              f"this happens")
    if len(found_w):
        print(f"min witness: {int(found_w.min())}   max witness: {int(found_w.max())}   "
              f"mean: {found_w.mean():.2f}")
    print(f"base time: {time.time() - t_base:.1f}s   sieve time: {t_sieve:.1f}s   "
          f"total time: {total_time:.1f}s")
    if partial:
        print("NOTE: the base was manually capped (--base-cap) -- this is NOT a full "
              "primality certification, only a quick test of the mechanism.")
    print("=" * 78)


if __name__ == "__main__":
    main()
