# python/ — script and results index

Two independent threads share this folder. The sections below, starting from
"Structural probes of the Goldbach window", concern empirical support for
`WitnessStepBound`/`SmallWitness` in the `StructuralGoldbach` formalization
(`F:\OneDrive\Publiczny\Dowody_MR\Goldbach_Conjecture\lean\`) -- i.e. the hypothesis
that the smallest Goldbach witness `g(n)` at cascade step `k` satisfies
`g(n) ≤ D·(k+1)^d` (measured: D≈3, d≈2). Below, in working order: from the earliest
probes (`base_puncture_*`, `index_sum_verify*`, `diagonal_split.py`) through
successive `witness_scan*` versions (statistics/correlations) to the final, correct
verification branch (`witness_verify_stepbound.py` + orchestration) and helper tools.

The "window_* family (sieve as an oracle for StructuralWindow)" section right below
is a separate thread: numerical verification of the `StructuralWindow.Core`/
`ShortInterval` sieve (Bertrand/Legendre/Hoheisel/Ingham/Huxley/BHP), unrelated to
the Goldbach witness.

## window_* family (sieve as an oracle for StructuralWindow)

**`window_sieve_experiment.py`** -- the first script of this thread: compares sieve
cost between the Bertrand window (`W=A`) and BHP (`θ=0.52`, `W=⌈A^0.52⌉`), on
anchors from 10³ up to (extended by the user manually) 10¹⁵-10¹⁶. Mirrors
`StructuralWindow.Core.isVoid`/`windowHasVoid`'s `sieve_window` function: sieving by
crossing out multiples of the active base `p²≤top`, counting work and survivors.
Source of the sieve-cost table in `LaTex/A Structural Window.tex` (§sec:sievecost).
Produces: stdout only.

**`window_sieve_legendre_experiment.py`** -- an extension of the above: the
comparison baseline is now Legendre's own law (`legendreLaw(A)=2⌊√A⌋+1`), set
alongside BHP (θ=0.52) and two uncited probes below θ=0.5 (θ=0.49, θ=0.3). Part 1:
the same cost/survivor table as above. Part 2: a dense `scan_failures` scan --
looks for anchors A where the window `(A,A+W]` comes out of the sieve completely
empty (`windowHasVoid` actually fails, not just unproven) -- distinguishes noise on
small windows from a persistent failure. Result: BHP/θ=0.49 -- a handful of
failures, all A<120, no recurrence; θ=0.3 -- 3966/59999 failures (6.6%), including
1981 at W≥20, not tapering off by the end of the range. Source of
`Remark~\ref{rem:persistfail}` in the tex (§sec:squaregrid).
Produces: stdout only.

**`window_squarelaw_experiment.py`** -- numerical counterpart of
`StructuralWindow.ShortInterval.squareLaw`: rounds the true (already `⌈·⌉`) top
`k²+law(θ,k²)` UP to the nearest perfect square, giving every family member
(Hoheisel/Ingham/Huxley/BHP) a closed, safely-wider square form directly comparable
with the exact forms of Bertrand (`k²`) and Legendre (`2k+1`). Tested at
k=10,100,1000; 144,535 survivors verified prime (sympy). Also includes a
"coupled-range check" section: whether `squareLaw(k)≤k²` -- turns out false for
Hoheisel at these k (overflow past the coupled range), true for the rest -- hence
there is no theorem for this in Lean (deliberately, since it would be false as a
general theorem).
Produces: stdout only.

**`window_grid_degree_experiment.py`** -- answers the question of whether a
higher-degree grid (cube, fourth power...) instead of a square fixes Hoheisel's
overflow at smaller k. Two cross-sections of the same phenomenon: at FIXED k, the
transition threshold is practically independent of grid degree n=2..5; at FIXED
anchor A, the threshold depends strongly on n, because k=A^(1/n) shrinks as n
grows, and it's k -- not the grid's shape -- that governs the threshold.
Conclusion: switching to a cube/fourth-power doesn't fix the overflow faster, it
only delays it (at A~10¹⁵ the square and cube are already clean, the fourth power
only becomes clean at A~10¹⁸). A purely informational note, no theorem in Lean.
Produces: stdout only.

## Structural probes of the Goldbach window

**`base_puncture_scan.py`** -- measures how quickly coverage of the Goldbach window
`[4,118]` collapses under exhaustive "puncturing" (removal) of subsets of odd
primes from the base, via combinatorial unranking C(m,k) (for parallelization).
Result: even the FULL base covers only 87.93% of the window at pmax=60 --
consistent with the self-sufficiency bound B+2.
Produces: `base_puncture_summary.txt`.

**`base_puncture_scan2.py`** -- an extension of the above: splits the per-subset
window into a "core" zone (n ≤ Pmin(S)+Pmax(S), guaranteed by necessity) and an
"extension" zone (beyond the core).
Produces: `base_puncture_summary2.txt`.

**`index_sum_verify.py`** -- builds Goldbach sums purely from base INDICES (not
values), substituting values only at the end; checks that this reproduces exactly
`reachableSums` from `MonotoneReach.lean`. Three independent methods (ascending by
index / descending / ground truth via direct checking) must agree -- and they do,
across every test (pmax=7,30,60,97).
Produces: stdout printout only (no output file).

**`index_sum_verify2.py`** -- a fix to the above: Pmax must be a genuine prime
(validated), and the target window is the full reach of the index table
`[2·Pmin, 2·Pmax]` (the corners from `MonotoneReach.lean`), not an arbitrary
`[4, 2·Pmax]`.
Produces: stdout.

**`index_sum_verify3.py`** -- like v2, but the window is narrowed to the CORE zone
`[2·Pmin, Pmin+Pmax]`. Tests whether construction from indices alone fully
reproduces what `sum_with_min_in_necessity_zone` promises in `MonotoneReach.lean`.
Result: 100% coverage in every test, without exception.
Produces: stdout.

**`index_sum_verify4.py`** -- a two-stage version driven by the REAL
`StructuralWindow.Cascade` (not manually chosen Pmax pairs). For each cascade step
k→k+1: Phase 0 checks whether the old base alone already suffices up to
Pmax_new+1; Stage 1 computes the ceiling of new pairs PURELY from indices (formula
from `PairGrowth.lean`); Stage 2 substitutes values and measures how many of that
ceiling actually materialized as a new even number. Finds real gaps from step 5→6
upward, always patched by several new primes at once, never by the anchor alone.
Produces: stdout.

**`diagonal_split.py`** -- for every step of the real cascade and every even number
in the necessity zone `[4, Pmin+Pmax]`: enumerates all pairs p≤q with p+q=n,
classifies each as diagonal (p=q) or non-diagonal, and counts per-step how many
even numbers have ONLY a non-diagonal representation.
Produces: `diagonal_split_output.txt`.

## witness_scan family (Goldbach witness statistics)

**`witness_scan.py`** -- first version: computes the smallest witness g(n) for
every even n ≤ N, on the `anchor`/`top` cascade from `StructuralWindow.Cascade`.
Produces: `witness_by_step.csv` (worst-case witness per cascade step, extending the
D≈3,d≈2 measurement checked earlier only up to k=26) and `witness_records.csv` (one
row every time the running witness maximum increases -- a "witness record" along
with local context: prime gaps around p and q, residues mod 6/30).

**`witness_scan2.py`** -- Phase 1b: full statistical power instead of just records
(which only give O(log N) points). Tests H1 (whether n≡0 mod 3 has a
systematically smaller witness -- a callback to the mod-3 effect from
`analyze_goldbach_base_v2_2.py`) and H2 (whether local prime density around n/2
predicts witness size), against the RESIDUAL (deviation from that cascade step's
mean, not the raw value).
Produces: `witness_stats_summary.txt`.

**`witness_scan3.py`** -- Phase 3: tests whether CRT-composite modular exclusion
(`WitnessModular.lean`, `not_prime_of_modL_forced`) predicts witness size, where
raw local density (H2) didn't work. Computes `d_theory(n)` -- the theoretical
fraction of surviving candidates after exclusion modulo several small primes L
(SMALL_MODULI = [3,5,7,11,13,17,19,23]) -- and correlates it with the log-witness
residual.
Produces: `witness_stats_summary3.txt`.

**`witness_scan4_parallel.py`** -- extended Phase 3, multi-core version (sieve in
shared memory, `ProcessPoolExecutor`), extends SMALL_MODULI to 40 consecutive odd
primes, much larger N than the sandbox allowed.
Produces: `witness_stats_summary4.txt`.

**`witness_scan5_segmented.py`** -- a memory-bounded, fully vectorized rewrite of
the above: a segmented sieve (never the whole [0,2N] range at once -- the previous
version was limited to N≈1e9 at 64GB RAM) + numpy-vectorized CRT exclusion instead
of a per-(n, candidate, modulus) Python loop -- which was the source of >95% of the
previous version's runtime. Goal: N=1e10-1e11.
Produces: `witness_stats_summary5.txt`, `witness_by_step5.csv` (includes an
argmax_n column, used by `check_step_records.py`).

**`witness_scan6_diskprimes.py`** -- the same measurement as v5, but primality is
read from the ready-made prime warehouse on the H drive (`STORAGE_BIG\Range_0\`,
1819 files, contiguous coverage [0, ~6.0027e12]) instead of being sieved on the
fly -- 32.9x faster per window once the file is loaded (confirmed on real
hardware). Contains `FileIndex`/`PrimeStore`/`sieve_window_disk`, later reused in
`witness_verify_warehouse.py`.
Produces: no output files of its own in this folder (a measurement tool/library;
`bench_disk_primes.py` measures its throughput separately).

**`check_step_records.py`** -- tests a sharper hypothesis than the population-wide
correlation: whether witness RECORDS (argmax_n per cascade step) have
systematically lower d_actual (the actual fraction of surviving CRT candidates)
than the population average. Result: YES, strongly -- mean d_actual of records is
76.5% of the population average at k_size=4, dropping to 42.9% at k_size=40, p
down to 1.49e-8.
Input: `witness_by_step5.csv` (+ optionally `witness_stats_summary5.txt`).
Produces: prints the test result to stdout.

## Verification of the actual WitnessStepBound (current/correct branch)

**`witness_verify_warehouse.py`** -- an exhaustive EXISTENCE-ONLY witness verifier
for `[4, warehouse_max]`, reading primes from disk (fast, not trial division).
**Deemed deprecated** -- superseded by `witness_verify_stepbound.py`, which covers
the same range correctly and additionally tests the actual StepBound condition
(not a flat existence cap).
Produces: no output files left in this folder (this version's checkpoints are not
compatible with the newer one).

**`witness_verify_stepbound.py`** -- the MAIN, CORRECT tool. Tests the exact Lean
condition `WitnessStepBound`: for n at cascade step k, `witness(n) ≤ D·(k+1)^d`
(D=3.0, d=2.0), not a flat existence cap. Builds the full anchor/top cascade (or
loads a ready one from `--cascade-file`), dynamically trims the base to the range
needed per chunk, and stops (exit 1) at the FIRST violation -- either a missing
witness under WITNESS_CAP (serious), or a witness exceeding D·(k+1)^d.
Checkpoints after every chunk to a `.ckpt` file next to it (the name contains the
range [start,target]). Run multi-instance via `witness_dispatch.py` or in waves via
`witness_orchestrator.py`.
Produces: `witness_verify_stepbound_<start>_<target>.ckpt` (one per
instance/range -- here 8 from the dispatch test, plus 1 full-range one).

**`witness_dispatch.py`** -- a one-shot splitter of the range `[lo,hi]` into N
equal (even-boundary) subranges for `witness_verify_stepbound.py`; builds and saves
the shared cascade ONCE (`build_shared_cascade`), so no instance recomputes it.
Prints ready-to-run commands for manual launch (`--launch-local` exists, but is not
confirmed fully reliable -- manual `nohup ... &` is recommended).
Produces: `witness_cascade_shared_to_<target>.json` (the shared cascade) + prints
commands (no files).

**`witness_dispatch_status.py`** -- reads every `witness_verify_stepbound_*.ckpt` +
`instanceN.log` in the folder, prints a status table (progress %, rate,
DONE/STOPPED/running). Percentage is computed relative to the instance's OWN range
(`start`→`target`), not relative to 0.
Input: `.ckpt` and `instance*.log` files next to it in this folder.
Produces: prints a table to stdout (no file).

**`witness_orchestrator.py`** -- the BEST orchestration pattern (modeled on a
wave-based orchestrator design the author had already built for a separate
prime-generation project): a long-running process that launches waves
of N parallel `witness_verify_stepbound.py` workers over successive range packets,
waits for the WHOLE wave to finish, prints one aggregate rate/ETA report, and
resumes. State (next_packet, cumulative time) lives in
`witness_orchestrator_state.json` -- trivially resumable. Has a built-in memory
usage estimate at startup (`instances × chunk_width`) as an OOM warning.
Produces: `witness_orchestrator_state.json`, worker logs in the `orchestrator_packets/`
subfolder (none of these are present in this folder yet -- they are only created
when the script is run).

## Helper infrastructure (I/O, viewing, benchmarking)

**`even_dump_benchmark.py`** -- the dumbest possible baseline: writes every even
number 4..N to a binary file (uint64) in 50M chunks, measures throughput. Used to
isolate I/O speed from witness-search logic bugs.
Produces: a binary file at the path given by `--out` (not left in this folder --
written e.g. to `~/even_dump.bin`).

**`view_bin_numbers.py`** -- a standalone viewer for the same uint64 binary file
format (memmap, without loading the whole thing). Flags: `--start`, `--count`,
`--index`, `--value` (binary search). Prints a summary, the first/last 10, a
sanity check (sorted, gaps).
Produces: stdout only.

**`browse_bin_numbers.py`** -- an interactive pager for the same file format.
Commands: n/next, p/prev, g<nr>, i<idx>, s<n> (page size), q. Default page: 20
numbers.
Produces: stdout only (interactive).

**`bench_disk_primes.py`** -- measures disk throughput for reading the prime
warehouse (loading the file, building the sieve window) -- the source of the
"32.9x faster" figure cited in `witness_scan6_diskprimes.py`'s docstring.
Produces: prints the benchmark result to stdout.

## Output files (data, not scripts)

| File | Produced by |
|---|---|
| `base_puncture_summary.txt` | `base_puncture_scan.py` |
| `base_puncture_summary2.txt` | `base_puncture_scan2.py` |
| `diagonal_split_output.txt` | `diagonal_split.py` |
| `witness_by_step.csv`, `witness_records.csv` | `witness_scan.py` |
| `witness_stats_summary.txt` | `witness_scan2.py` |
| `witness_stats_summary3.txt` | `witness_scan3.py` |
| `witness_stats_summary4.txt` | `witness_scan4_parallel.py` |
| `witness_stats_summary5.txt`, `witness_by_step5.csv` | `witness_scan5_segmented.py` |
| `witness_cascade_shared_to_4100000000000000000.json` | `witness_dispatch.py` (shared cascade) |
| `witness_verify_stepbound_*.ckpt` (8 files) | `witness_verify_stepbound.py`, one instance per file, launched via `witness_dispatch.py` (test [700000002, 4.1e18], 8 instances) |
| `instance1.log` … `instance8.log`, `run_log.txt` | logs from manually launched instances of `witness_dispatch.py`/`witness_verify_stepbound.py` |

## State of knowledge (summary)

The real, open formal goal is `WitnessStepBound`: `g(n) ≤ D·(k+1)^d` with D≈3,
d≈2, checked without exception up to k=26 in the original data and further along
ongoing via `witness_verify_stepbound.py`. Reaching the actual world record
(~4.0005×10^18, Gridbach, December 2025) by an exhaustive method is astronomically
out of reach (on the order of thousands-to-tens-of-thousands of compute-years even
at high parallelism) -- the current work (`witness_orchestrator.py` +
`witness_verify_stepbound.py`) does not aim to reach that boundary, only to push
forward as efficiently and methodologically correctly as possible and catch any
counterexample as fast as possible.
