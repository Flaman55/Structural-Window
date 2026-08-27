"""
view_bin_numbers.py -- viewer for raw uint64 binary number files (the format both
even_dump_benchmark.py and the H: prime warehouse use: sorted/sequential uint64,
little-endian, no header, one 8-byte value after another).

Uses np.memmap so it never loads the whole file into RAM -- safe to point at a
multi-terabyte file, it only reads the small slice you ask for.

Usage:
    python view_bin_numbers.py /tmp/even_dump.bin                  # summary + first/last 10
    python view_bin_numbers.py /tmp/even_dump.bin --start 0 --count 20
    python view_bin_numbers.py /tmp/even_dump.bin --start -20      # last 20 (negative = from end)
    python view_bin_numbers.py /tmp/even_dump.bin --index 12345    # value at position 12345
    python view_bin_numbers.py /tmp/even_dump.bin --value 999999999936  # find this value (binary search, requires sorted file)
"""
import argparse
import os
import sys

import numpy as np


def human_bytes(n):
    for unit in ["B", "KB", "MB", "GB", "TB"]:
        if n < 1024:
            return f"{n:.2f}{unit}"
        n /= 1024
    return f"{n:.2f}PB"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("file", type=str)
    ap.add_argument("--start", type=int, default=0,
                     help="index to start showing from (negative = from end)")
    ap.add_argument("--count", type=int, default=10, help="how many values to show")
    ap.add_argument("--index", type=int, default=None, help="show a single value at this index")
    ap.add_argument("--value", type=int, default=None,
                     help="binary-search for this value (file must be sorted ascending)")
    args = ap.parse_args()

    if not os.path.exists(args.file):
        print(f"no such file: {args.file}")
        sys.exit(1)

    size_bytes = os.path.getsize(args.file)
    if size_bytes % 8 != 0:
        print(f"WARNING: file size ({size_bytes} B) is not a multiple of 8 -- "
              f"the file may be truncated (e.g. interrupted mid-write). The last "
              f"{size_bytes % 8} bytes will be ignored.")
    n_values = size_bytes // 8

    print(f"file: {args.file}")
    print(f"size: {human_bytes(size_bytes)} ({size_bytes:,} B)")
    print(f"number of values (uint64): {n_values:,}")

    if n_values == 0:
        print("empty file, nothing to show")
        return

    arr = np.memmap(args.file, dtype="<u8", mode="r", shape=(n_values,))

    if args.value is not None:
        idx = int(np.searchsorted(arr, args.value))
        found = idx < n_values and arr[idx] == args.value
        print(f"\nsearched value {args.value:,}: "
              f"{'FOUND at index ' + format(idx, ',') if found else 'NOT in the file'}")
        lo = max(0, idx - 3)
        hi = min(n_values, idx + 4)
        print(f"context (indices {lo}..{hi - 1}):")
        for i in range(lo, hi):
            marker = "  <-- here" if i == idx and found else ""
            print(f"  [{i:,}] {int(arr[i]):,}{marker}")
        return

    if args.index is not None:
        idx = args.index if args.index >= 0 else n_values + args.index
        if not (0 <= idx < n_values):
            print(f"index {args.index} is out of range [0, {n_values - 1}]")
            sys.exit(1)
        print(f"\n[{idx:,}] = {int(arr[idx]):,}")
        return

    print(f"\nfirst {min(10, n_values)}:")
    for i in range(min(10, n_values)):
        print(f"  [{i:,}] {int(arr[i]):,}")

    print(f"\nlast {min(10, n_values)}:")
    for i in range(max(0, n_values - 10), n_values):
        print(f"  [{i:,}] {int(arr[i]):,}")

    if args.start != 0 or args.count != 10:
        start = args.start if args.start >= 0 else max(0, n_values + args.start)
        end = min(n_values, start + args.count)
        print(f"\nrange [{start:,}:{end:,}):")
        for i in range(start, end):
            print(f"  [{i:,}] {int(arr[i]):,}")

    # sanity check: sorted + spacing (should be exactly 2 for an even-number dump)
    if n_values >= 2:
        sample_n = min(1000, n_values)
        sample = arr[:sample_n]
        diffs = np.diff(sample)
        all_two = bool(np.all(diffs == 2))
        print(f"\nquick test (first {sample_n:,} values): "
              f"ascending={bool(np.all(diffs > 0))}, all spacings==2: {all_two}")


if __name__ == "__main__":
    main()
