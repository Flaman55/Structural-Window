"""
even_dump_benchmark.py -- minimal baseline benchmark, deliberately dumb: writes every even
number from 4 up to N into a binary file (uint64, little-endian, same raw format as the
prime warehouse files), nothing else -- no primality, no CRT, no mmap, no disk reads.

WHY: to separate "is this machine/WSL setup slow at huge-N work in general" from "is
witness_scan6_diskprimes.py's own logic the bottleneck." If this trivial program also
bogs down or misbehaves at some scale, that points at something systemic (WSL, disk,
Python overhead) rather than anything specific to the witness-search code. If this stays
fast and linear far beyond where the real script struggles, that confirms the problem
really was in the real script's logic (matches what we already found and fixed: an
82 GiB intermediate array from computing CRT residues over an entire ~275M-n chunk at
once instead of in mini-segment-sized pieces).

At large N the output file itself would be enormous (N/2 numbers x 8 bytes -- e.g. N=1e12
alone is 4 TB) so this is deliberately NOT meant to be run to completion at huge N. It
reports throughput continuously; Ctrl+C any time once the rate looks stable and use that
number to extrapolate how far N could realistically go in a given time budget, without
needing to actually finish writing a multi-terabyte file.

Usage: python even_dump_benchmark.py --n 1000000000000 --out /tmp/even_dump.bin
       (or run with no args for interactive prompts)

Reports every ~5% of N or every 10 seconds (whichever comes first), plus a final summary
on Ctrl+C or completion.
"""
import argparse
import os
import sys
import time

import numpy as np

CHUNK_SIZE = 50_000_000  # numbers generated/written per batch -- large enough to amortize
                          # Python-level overhead, small enough to stay memory-light
                          # (50M x 8 bytes = 400MB per chunk, transient, freed each loop)


def _parse_int(raw, default):
    raw = raw.strip().replace("_", "").replace(",", "")
    return int(raw) if raw else default


def human_bytes(n):
    for unit in ["B", "KB", "MB", "GB", "TB"]:
        if n < 1024:
            return f"{n:.1f}{unit}"
        n /= 1024
    return f"{n:.1f}PB"


def main():
    if len(sys.argv) > 1:
        ap = argparse.ArgumentParser()
        ap.add_argument("--n", type=int, required=True)
        ap.add_argument("--out", type=str, default="even_dump.bin")
        args = ap.parse_args()
        N, out_path = args.n, args.out
    else:
        N = _parse_int(input("N (note: the output file will be ~N/2 * 8 bytes): "),
                        1_000_000_000)
        out_path = input("output file (Enter for even_dump.bin): ").strip() \
            or "even_dump.bin"

    est_bytes = (N // 2) * 8
    print(f"[main] N={N:,} -- estimated file size: {human_bytes(est_bytes)} "
          f"({N//2:,} even numbers)", flush=True)
    print(f"[main] writing to {out_path} -- Ctrl+C at any time, the rate is "
          f"reported continuously, no need to wait until the end", flush=True)

    t_start = time.time()
    t_last_report = t_start
    written = 0
    cur = 4

    try:
        with open(out_path, "wb") as f:
            while cur <= N:
                hi = min(N, cur + 2 * CHUNK_SIZE - 2)
                chunk = np.arange(cur, hi + 1, 2, dtype="<u8")
                f.write(chunk.tobytes())
                written += len(chunk)
                cur = hi + 2

                now = time.time()
                if now - t_last_report >= 10 or cur > N:
                    elapsed = now - t_start
                    rate = written / elapsed if elapsed > 0 else 0
                    mb_rate = (written * 8 / 1e6) / elapsed if elapsed > 0 else 0
                    pct = min(100.0, 100 * (cur - 4) / max(1, N - 4))
                    print(f"[main]   {written:,} numbers written ({pct:.1f}%), "
                          f"{elapsed:.1f}s, rate={rate:,.0f} numbers/s "
                          f"({mb_rate:.1f} MB/s)", flush=True)
                    t_last_report = now
    except KeyboardInterrupt:
        elapsed = time.time() - t_start
        rate = written / elapsed if elapsed > 0 else 0
        mb_rate = (written * 8 / 1e6) / elapsed if elapsed > 0 else 0
        print(f"\n[main] interrupted -- {written:,} numbers in {elapsed:.1f}s, "
              f"rate={rate:,.0f} numbers/s ({mb_rate:.1f} MB/s)", flush=True)
        proj_1e12 = (1_000_000_000_000 // 2) / rate / 3600 if rate > 0 else float("nan")
        print(f"[main] at this rate: N=1e12 would take approx. {proj_1e12:.1f}h "
              f"(generation+write only, without the script's logic)", flush=True)
        try:
            os.remove(out_path)
            print(f"[main] removed the partial file {out_path}", flush=True)
        except OSError:
            pass
        return

    elapsed = time.time() - t_start
    rate = written / elapsed if elapsed > 0 else 0
    print(f"[main] done -- {written:,} numbers in {elapsed:.1f}s, "
          f"rate={rate:,.0f} numbers/s", flush=True)


if __name__ == "__main__":
    main()
