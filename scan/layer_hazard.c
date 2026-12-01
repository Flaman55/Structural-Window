/*
 * layer_hazard.c -- hit rate per base position in the shifted windows of Goldbach layer targets.
 *
 * Same layers as layer_witness.c: consecutive primes r < s with s - r >= MIN_GAP, composite odd
 * offsets c <= s - r + 1, target n = r + c. Walking down the base, position j is the j-th prime
 * q below r (k = r - q); the trial at position j succeeds when c + k is prime. Every trial up to
 * and including the first success is recorded.
 *
 * Three predictions are summed per trial:
 *   p0 = 2 / ln(c + k)                      (c + k is odd)
 *   pS = p0 * prod_{3 <= p <= PMAX} f_p(n),  f_p = p/(p-1) if p | n, else p(p-2)/(p-1)^2
 *   pA = same product over active rings only (odd p with p*p <= c + k)
 * pS is the local (singular-series) correction: q runs over the p-1 nonzero residues mod p, and
 * c + k = n - q is divisible by p exactly when q = n mod p, impossible when p | n.
 *
 * Output OUT.csv: one row per (position bucket, class), class = n mod 3 == 0 or not:
 *   j,three_divides_n,trials,hits,sum_p0,sum_pS
 * with kappa0 = hits/sum_p0 and kappaS = hits/sum_pS read off directly (kappaS ~ 1 when the
 * local correction explains the rate).
 * A second section bins the same trials by m = c + k in powers of two (m_bin_log2 = floor(log2 m)):
 *   m_bin_log2,three_divides_n,trials,hits,sum_p0,sum_pS,sum_pActive
 *
 * Usage: layer_hazard START LENGTH OUT.csv [KMAX=1000000] [MIN_GAP=8] [PMAX=1000]
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

typedef uint64_t u64;
typedef uint32_t u32;

static u64 isqrt64(u64 n) {
    u64 x = (u64)sqrtl((long double)n);
    while (x * x > n) x--;
    while ((x + 1) * (x + 1) <= n) x++;
    return x;
}

/* odd-only bit sieve up to n: bit i <-> 2i+1, set = composite */
static u32 *base_primes(u64 n, u64 *count) {
    u64 nb = n / 2 + 1;
    uint8_t *bits = calloc(nb / 8 + 1, 1);
    if (!bits) { fprintf(stderr, "out of memory (base sieve)\n"); exit(1); }
    for (u64 i = 1; (2 * i + 1) * (2 * i + 1) <= n; i++) {
        if (bits[i >> 3] & (1u << (i & 7))) continue;
        u64 p = 2 * i + 1;
        for (u64 j = (p * p) / 2; j < nb; j += p) bits[j >> 3] |= (uint8_t)(1u << (j & 7));
    }
    u64 c = 1;
    for (u64 i = 1; 2 * i + 1 <= n; i++) if (!(bits[i >> 3] & (1u << (i & 7)))) c++;
    u32 *pr = malloc(c * sizeof(u32));
    if (!pr) { fprintf(stderr, "out of memory (base primes)\n"); exit(1); }
    u64 k = 0;
    if (n >= 2) pr[k++] = 2;
    for (u64 i = 1; 2 * i + 1 <= n; i++) if (!(bits[i >> 3] & (1u << (i & 7)))) pr[k++] = (u32)(2 * i + 1);
    free(bits);
    *count = k;
    return pr;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: %s START LENGTH OUT.csv [KMAX] [MIN_GAP] [PMAX]\n", argv[0]);
        return 1;
    }
    u64 start = strtoull(argv[1], 0, 10), length = strtoull(argv[2], 0, 10);
    const char *out = argv[3];
    u64 kmax = argc > 4 ? strtoull(argv[4], 0, 10) : 1000000;
    u64 min_gap = argc > 5 ? strtoull(argv[5], 0, 10) : 8;
    u64 pmax = argc > 6 ? strtoull(argv[6], 0, 10) : 1000;
    if (start < kmax + 3) { fprintf(stderr, "START must exceed KMAX + 3\n"); return 1; }

    u64 lo = start - kmax, hi = start + length + 2000;
    u64 smax = isqrt64(hi) + 1;
    u64 nbase;
    u32 *bp = base_primes(smax, &nbase);
    u64 wlen = hi - lo;
    uint8_t *comp = calloc(wlen, 1);
    if (!comp) { fprintf(stderr, "out of memory (window)\n"); return 1; }
    for (u64 i = 0; i < nbase; i++) {
        u64 p = bp[i];
        u64 m = (lo + p - 1) / p * p;
        if (m < p * p) m = p * p;
        for (; m < hi; m += p) comp[m - lo] = 1;
    }
    u64 smallmax = kmax + 4000;
    uint8_t *sc = calloc(smallmax + 1, 1);
    sc[0] = sc[1] = 1;
    for (u64 p = 2; p * p <= smallmax; p++)
        if (!sc[p]) for (u64 m = p * p; m <= smallmax; m += p) sc[m] = 1;
    /* odd primes 3..PMAX and their non-divisor factors */
    u64 nsp = 0; u64 sp[2000]; double fdiv[2000], fnot[2000];
    for (u64 p = 3; p <= pmax && nsp < 2000; p++) if (!sc[p]) {
        sp[nsp] = p; fdiv[nsp] = (double)p / (p - 1);
        fnot[nsp] = (double)p * (p - 2) / ((double)(p - 1) * (p - 1)); nsp++;
    }
    double fall = 1; for (u64 i = 0; i < nsp; i++) fall *= fnot[i];

    u64 np = 0;
    for (u64 i = 0; i < wlen; i++) if (!comp[i] && lo + i > 1) np++;
    u64 *P = malloc(np * sizeof(u64));
    np = 0;
    for (u64 i = 0; i < wlen; i++) if (!comp[i] && lo + i > 1) P[np++] = lo + i;
    free(comp);

    enum { JB = 64, MB = 40 };
    static double mt[MB][2], mh[MB][2], m0[MB][2], mS[MB][2], mA[MB][2];
    static double trials[JB + 1][2], hits[JB + 1][2], e0[JB + 1][2], eS[JB + 1][2];

    for (u64 j = 0; j + 1 < np; j++) {
        u64 r = P[j], s = P[j + 1];
        if (r < start || r >= start + length) continue;
        u64 g = s - r;
        if (g < min_gap) continue;
        for (u64 c = 3; c <= g + 1; c += 2) {
            if (!sc[c]) continue;
            u64 n = r + c;
            double f = fall;
            for (u64 i = 0; i < nsp; i++) if (n % sp[i] == 0) f *= fdiv[i] / fnot[i];
            int cls = (n % 3 == 0);
            for (long long t = (long long)j - 1; t >= 0; t--) {
                u64 pos = j - (u64)t;          /* position: 1 = prime just below r */
                u64 k = r - P[t];
                if (k > kmax) break;
                double p0 = 2.0 / log((double)(c + k));
                int b = pos < JB ? (int)pos : JB;
                trials[b][cls] += 1; e0[b][cls] += p0; eS[b][cls] += p0 * f;
                /* active rings only: odd primes p with p*p <= c + k */
                u64 m = c + k; double fa = 1;
                for (u64 i = 0; i < nsp && sp[i] * sp[i] <= m; i++)
                    fa *= (n % sp[i] == 0) ? fdiv[i] : fnot[i];
                int mb = 0; while ((2ULL << mb) <= m && mb < MB - 1) mb++;
                mt[mb][cls] += 1; m0[mb][cls] += p0; mS[mb][cls] += p0 * f; mA[mb][cls] += p0 * fa;
                if (!sc[c + k]) { hits[b][cls] += 1; mh[mb][cls] += 1; break; }
            }
        }
    }
    FILE *fo = fopen(out, "w");
    if (!fo) { perror(out); return 1; }
    fprintf(fo, "j,three_divides_n,trials,hits,sum_p0,sum_pS\n");
    for (int b = 1; b <= JB; b++) for (int c = 0; c < 2; c++)
        if (trials[b][c] > 0)
            fprintf(fo, "%d%s,%d,%.0f,%.0f,%.3f,%.3f\n", b, b == JB ? "+" : "", c,
                    trials[b][c], hits[b][c], e0[b][c], eS[b][c]);
    fprintf(fo, "\nm_bin_log2,three_divides_n,trials,hits,sum_p0,sum_pS,sum_pActive\n");
    for (int b = 0; b < MB; b++) for (int c = 0; c < 2; c++)
        if (mt[b][c] > 0)
            fprintf(fo, "%d,%d,%.0f,%.0f,%.3f,%.3f,%.3f\n", b, c, mt[b][c], mh[b][c], m0[b][c], mS[b][c], mA[b][c]);
    fclose(fo);
    double T = 0, H = 0, E0 = 0, ES = 0;
    for (int b = 1; b <= JB; b++) for (int c = 0; c < 2; c++) {
        T += trials[b][c]; H += hits[b][c]; E0 += e0[b][c]; ES += eS[b][c];
    }
    fprintf(stderr, "window [%llu, %llu): trials=%.0f hits=%.0f kappa0=%.4f kappaS=%.4f (PMAX=%llu)\n",
            (unsigned long long)start, (unsigned long long)(start + length), T, H, H / E0, H / ES,
            (unsigned long long)pmax);
    for (int c = 0; c < 2; c++) {
        double t = 0, h = 0, a = 0, z = 0;
        for (int b = 1; b <= JB; b++) { t += trials[b][c]; h += hits[b][c]; a += e0[b][c]; z += eS[b][c]; }
        fprintf(stderr, "  3|n=%d: trials=%.0f kappa0=%.4f kappaS=%.4f\n", c, t, h / a, h / z);
    }
    free(P); free(sc); free(bp);
    return 0;
}
