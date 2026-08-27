"""
prime_source_primesieve.py -- generates a numpy array of primes up to N directly via
libprimesieve (ctypes), replacing the old "read from a pre-built disk warehouse"
mechanism (STORAGE_BIG/Range_0's Base_1GB_*.bin files) used throughout the witness_*
scripts in this folder up to 2026-08-06.

WHY (2026-08-06): the disk warehouse this project used to depend on has been deleted --
the "Prime Storage" project moved to on-the-fly primesieve generation (05_scripts/01_prime_sieve,
same session) and reached performance high enough that pre-generating and storing a 1.6TB
prime warehouse is no longer worth it for ANY consumer, including these witness scripts.
This module is the drop-in replacement: same output shape (sorted numpy int64 array of
primes up to N), zero disk I/O, zero warehouse dependency.

Uses primesieve's C API directly (not the primesieve.h C++ API, and not the third-party
`primesieve` PyPI package, which may not be installed) -- same low-level approach already
used by prime_sieve_engine_v3.c/prime_sieve_v3.py in the sibling "Prime Storage"
project, but simpler here: no segmented/sharded/atomic-buffer machinery needed, since this
just wants one flat sorted array of primes up to N, generated once per script run (not
once per orchestrated batch).
"""
import ctypes
import ctypes.util
import os
import sys

import numpy as np

UINT64_PRIMES = 13  # primesieve.h enum position (0-indexed: SHORT,USHORT,INT,UINT,LONG,
                     # ULONG,LONGLONG,ULONGLONG,INT16,UINT16,INT32,UINT32,INT64,UINT64)


def _find_libprimesieve():
    """Locates libprimesieve.so, checking (in order): an explicit PRIMESIEVE_LIB env
    var override, the standard system loader search path (ctypes.util.find_library --
    works once `make install`/`ldconfig` has registered it), and the H:\\primesieve build
    tree this project's own scripts already depend on (mirrors prime_sieve_v3.py's own
    lookup pattern for prime_sieve_engine_v3.so). Returns the first candidate that
    exists on disk (or the bare "libprimesieve.so" as a last resort, letting the OS
    loader's own search path have a final try) -- never raises here, ctypes.CDLL() is
    what actually reports a load failure, with a clearer error message (see
    _lib_handle()).
    """
    override = os.environ.get("PRIMESIEVE_LIB")
    if override:
        return override
    found = ctypes.util.find_library("primesieve")
    if found:
        return found
    for candidate in ("/mnt/h/primesieve/libprimesieve.so",
                      "/usr/local/lib/libprimesieve.so"):
        if os.path.exists(candidate):
            return candidate
    return "libprimesieve.so"


_lib = None


def _lib_handle():
    global _lib
    if _lib is None:
        path = _find_libprimesieve()
        try:
            _lib = ctypes.CDLL(path)
        except OSError as e:
            raise RuntimeError(
                f"failed to load libprimesieve ({path!r}) -- set the "
                f"PRIMESIEVE_LIB environment variable to the full path of libprimesieve.so/.so.12: {e}"
            ) from e
        _lib.primesieve_generate_primes.restype = ctypes.c_void_p
        _lib.primesieve_generate_primes.argtypes = [
            ctypes.c_uint64, ctypes.c_uint64,
            ctypes.POINTER(ctypes.c_size_t), ctypes.c_int,
        ]
        _lib.primesieve_free.restype = None
        _lib.primesieve_free.argtypes = [ctypes.c_void_p]
    return _lib


def generate_primes(start, stop):
    """Returns a sorted numpy int64 array of every prime p with start <= p <= stop
    (inclusive both ends, matching primesieve_generate_primes()'s own [start, stop]
    convention). The C-side buffer is copied into a numpy-owned array and freed
    immediately -- callers never touch raw ctypes memory."""
    if stop < start:
        return np.empty(0, dtype=np.int64)
    lib = _lib_handle()
    size = ctypes.c_size_t(0)
    ptr = lib.primesieve_generate_primes(
        ctypes.c_uint64(start), ctypes.c_uint64(stop), ctypes.byref(size), UINT64_PRIMES)
    if not ptr:
        raise RuntimeError(
            f"primesieve_generate_primes({start},{stop}) returned NULL (an errno-style "
            f"primesieve error, e.g. not enough memory for this range)")
    try:
        n = size.value
        buf = (ctypes.c_uint64 * n).from_address(ptr)
        arr = np.frombuffer(buf, dtype=np.uint64).astype(np.int64).copy()
    finally:
        lib.primesieve_free(ctypes.c_void_p(ptr))
    return arr


def generate_primes_up_to(n):
    """Convenience wrapper: every prime in [2, n]. This is the shape every witness_*
    script actually wants (a `full_base` array starting from 2), replacing the old
    `np.concatenate([np.fromfile(p, dtype='<u8')... for p in warehouse_files])`
    pattern 1:1 -- same dtype (int64), same sort order (ascending, primesieve's own
    output is already sorted), same semantics (a prefix taken via base_prefix()/
    np.searchsorted still means exactly what it used to)."""
    return generate_primes(2, n)


if __name__ == "__main__":
    # Quick self-test / CLI smoke test: python3 prime_source_primesieve.py [n]
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    primes = generate_primes_up_to(n)
    print(f"primes up to {n}: count={len(primes)}, first 10={primes[:10].tolist()}, "
          f"last 10={primes[-10:].tolist()}")
