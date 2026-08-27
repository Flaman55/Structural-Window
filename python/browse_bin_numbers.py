"""
browse_bin_numbers.py -- interactive pager for raw uint64 binary number files
(same format as even_dump_benchmark.py output and the H: prime warehouse files:
sorted/sequential uint64, little-endian, no header).

Uses np.memmap so it's safe on huge files -- only the currently viewed page is
ever touched.

Usage:
    python browse_bin_numbers.py ~/even_dump.bin
    python browse_bin_numbers.py ~/even_dump.bin --page-size 50

Commands while browsing:
    n / Enter        -- next page
    p                -- previous page
    g <nr>           -- jump to page <nr> (counting from 1)
    i <index>        -- jump to the page containing this index
    s <n>            -- change the page size to <n> numbers and go back to page 1
    q                -- quit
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
    ap.add_argument("--page-size", type=int, default=20)
    args = ap.parse_args()

    if not os.path.exists(args.file):
        print(f"no such file: {args.file}")
        sys.exit(1)

    size_bytes = os.path.getsize(args.file)
    n_values = size_bytes // 8
    if n_values == 0:
        print("empty file, nothing to browse")
        return

    arr = np.memmap(args.file, dtype="<u8", mode="r", shape=(n_values,))
    page_size = max(1, args.page_size)
    page = 0  # 0-indexed

    def total_pages():
        return max(1, (n_values + page_size - 1) // page_size)

    def show_page(p):
        start = p * page_size
        end = min(n_values, start + page_size)
        print(f"\n=== page {p + 1:,}/{total_pages():,} | indices [{start:,}:{end:,}) "
              f"of {n_values:,} total | {page_size:,} numbers/page ===")
        for i in range(start, end):
            print(f"  [{i:,}] {int(arr[i]):,}")

    print(f"file: {args.file}")
    print(f"size: {human_bytes(size_bytes)} ({size_bytes:,} B)")
    print(f"number of values: {n_values:,}")
    print(f"page: {page_size} numbers/page -> {total_pages():,} pages")
    print("commands: [n/Enter] next  [p] previous  [g <nr>] go to page  "
          "[i <idx>] go to index  [s <n>] page size  [q] quit")

    show_page(page)

    while True:
        try:
            cmd = input("\n> ").strip()
        except (EOFError, KeyboardInterrupt):
            print()
            break

        if cmd == "" or cmd in ("n", "next"):
            if page + 1 < total_pages():
                page += 1
            else:
                print("already on the last page")
            show_page(page)

        elif cmd in ("p", "prev"):
            if page > 0:
                page -= 1
            else:
                print("already on the first page")
            show_page(page)

        elif cmd.split()[0:1] == ["g"]:
            parts = cmd.split()
            if len(parts) == 2 and parts[1].lstrip("-").isdigit():
                target = max(1, min(total_pages(), int(parts[1]))) - 1
                page = target
                show_page(page)
            else:
                print("usage: g <page_number>")

        elif cmd.split()[0:1] == ["i"]:
            parts = cmd.split()
            if len(parts) == 2 and parts[1].lstrip("-").isdigit():
                idx = max(0, min(n_values - 1, int(parts[1])))
                page = idx // page_size
                show_page(page)
            else:
                print("usage: i <index>")

        elif cmd.split()[0:1] == ["s"]:
            parts = cmd.split()
            if len(parts) == 2 and parts[1].isdigit() and int(parts[1]) > 0:
                cur_first_idx = page * page_size
                page_size = int(parts[1])
                page = cur_first_idx // page_size
                print(f"page size set to {page_size:,}")
                show_page(page)
            else:
                print("usage: s <numbers_per_page>")

        elif cmd in ("q", "quit", "exit"):
            break

        else:
            print("unknown command. [n] next  [p] previous  [g <nr>]  "
                  "[i <idx>]  [s <n>]  [q] quit")


if __name__ == "__main__":
    main()
