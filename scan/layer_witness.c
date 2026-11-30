/*
 * layer_witness.c -- measure the shifted-window witnesses of Goldbach layer targets.
 *
 * For consecutive primes r < s with gap g = s - r >= MIN_GAP, the edge-propagation layer exposes
 * the even targets r + c, c odd, 3 <= c <= g + 1. A prime offset c is covered by the pair (r, c).
 * For a composite offset c the target needs a prime q = r - k below r with c + k prime
 * (StructuralWindow.Goldbach.ReflectedWindow: layer_rep_iff_shift). This program finds, for every
 * composite offset, the smallest such k (k*), i.e. the nearest void of the shifted window
 * {c + k : r - k prime}, and the number of voids with k <= KCOUNT.
 *
 * It also records j*, the position of that void in the base counted down from r (r itself is
 * position 0, the prime below r position 1, ...): the window measured in base positions rather
 * than in distance.
 *
 * Output (CSV, one line per gap >= MIN_GAP):
 *   r,gap,composite_offsets,max_kstar,c_at_max,sum_kstar,min_voids_K,max_jstar,sum_jstar
 * where max_kstar = -1 if some composite offset has no void with k <= KMAX, and min_voids_K is the
 * smallest number of voids with k <= KCOUNT over the composite offsets of the layer.
 * A summary (per-gap maxima, the worst layer, max k* / log^2 r) goes to stderr and to OUT.summary.
 *
 * Usage: layer_witness START LENGTH OUT.csv [KMAX=1000000] [KCOUNT=10000] [MIN_GAP=8]
 * START + LENGTH must stay below 2^62. Sieving primes up to sqrt(START + LENGTH) are kept in
 * memory as a bit array of odd numbers (sqrt(1e18) = 1e9 -> 64 MB).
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
        fprintf(stderr, "usage: %s START LENGTH OUT.csv [KMAX] [KCOUNT] [MIN_GAP]\n", argv[0]);
        return 1;
    }
    u64 start = strtoull(argv[1], 0, 10), length = strtoull(argv[2], 0, 10);
    const char *out = argv[3];
    u64 kmax = argc > 4 ? strtoull(argv[4], 0, 10) : 1000000;
    u64 kcount = argc > 5 ? strtoull(argv[5], 0, 10) : 10000;
    u64 min_gap = argc > 6 ? strtoull(argv[6], 0, 10) : 8;
    if (kcount > kmax) kcount = kmax;
    if (start < kmax + 3) { fprintf(stderr, "START must exceed KMAX + 3\n"); return 1; }

    /* window [lo, hi): primes below r down to r - KMAX, and the gaps inside [start, start+length) */
    u64 lo = start - kmax, hi = start + length + 2000; /* margin for the last gap */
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
    /* small-prime table for c + k <= KMAX + max offset */
    u64 smallmax = kmax + 4000;
    uint8_t *sc = calloc(smallmax + 1, 1);
    sc[0] = sc[1] = 1;
    for (u64 p = 2; p * p <= smallmax; p++)
        if (!sc[p]) for (u64 m = p * p; m <= smallmax; m += p) sc[m] = 1;

    /* primes of the window, ascending */
    u64 np = 0;
    for (u64 i = 0; i < wlen; i++) if (!comp[i] && lo + i > 1) np++;
    u64 *P = malloc(np * sizeof(u64));
    np = 0;
    for (u64 i = 0; i < wlen; i++) if (!comp[i] && lo + i > 1) P[np++] = lo + i;
    free(comp);

    FILE *f = fopen(out, "w");
    if (!f) { perror(out); return 1; }
    fprintf(f, "r,gap,composite_offsets,max_kstar,c_at_max,sum_kstar,min_voids_K,max_jstar,sum_jstar\n");
    enum { JH = 4096 };
    static u64 jhist[JH + 1];
    long long worst_j = -1; u64 worstj_r = 0, worstj_c = 0;
    long double jsum_all = 0;

    u64 layers = 0, offsets_total = 0, failures = 0;
    long long worst_k = -1; u64 worst_r = 0, worst_c = 0, worst_g = 0;
    double worst_ratio = 0; u64 ratio_r = 0;
    long long gmax_k[2001]; for (int i = 0; i <= 2000; i++) gmax_k[i] = -2;

    for (u64 j = 0; j + 1 < np; j++) {
        u64 r = P[j], s = P[j + 1];
        if (r < start || r >= start + length) continue;
        u64 g = s - r;
        if (g < min_gap) continue;
        u64 ncomp = 0, cmax = 0; long long kmx = 0; u64 ksum = 0; u64 vmin = (u64)-1;
        long long jmx = 0; u64 jsum = 0;
        int fail = 0;
        for (u64 c = 3; c <= g + 1; c += 2) {
            if (!sc[c]) continue; /* prime offset: k = 0 */
            ncomp++;
            long long kstar = -1, jstar = -1; u64 voids = 0;
            for (long long t = (long long)j; t >= 0; t--) {
                u64 k = r - P[t];
                if (k > kmax) break;
                if (!sc[c + k]) {
                    if (kstar < 0) { kstar = (long long)k; jstar = (long long)j - t; }
                    if (k <= kcount) voids++;
                    else break;
                } else if (k > kcount && kstar >= 0) break;
            }
            if (kstar < 0) { fail = 1; failures++; kmx = -1; cmax = c; }
            else {
                ksum += (u64)kstar;
                jsum += (u64)jstar;
                jsum_all += jstar;
                jhist[jstar < JH ? jstar : JH]++;
                if (jstar > jmx) jmx = jstar;
                if (jstar > worst_j) { worst_j = jstar; worstj_r = r; worstj_c = c; }
                if (!fail && kstar > kmx) { kmx = kstar; cmax = c; }
            }
            if (voids < vmin) vmin = voids;
        }
        if (ncomp == 0) { vmin = 0; }
        layers++; offsets_total += ncomp;
        fprintf(f, "%llu,%llu,%llu,%lld,%llu,%llu,%llu,%lld,%llu\n", (unsigned long long)r,
                (unsigned long long)g, (unsigned long long)ncomp, kmx,
                (unsigned long long)cmax, (unsigned long long)ksum,
                (unsigned long long)(ncomp ? vmin : 0), jmx, (unsigned long long)jsum);
        if (g <= 2000 && kmx > gmax_k[g]) gmax_k[g] = kmx;
        if (kmx > worst_k) { worst_k = kmx; worst_r = r; worst_c = cmax; worst_g = g; }
        double L = log((double)r);
        if (kmx > 0 && kmx / (L * L) > worst_ratio) { worst_ratio = kmx / (L * L); ratio_r = r; }
    }
    fclose(f);

    char sp[4096]; snprintf(sp, sizeof sp, "%s.summary", out);
    FILE *g2 = fopen(sp, "w");
    FILE *outs[2] = { stderr, g2 };
    for (int o = 0; o < 2; o++) {
        FILE *h = outs[o]; if (!h) continue;
        fprintf(h, "window [%llu, %llu), KMAX=%llu, KCOUNT=%llu, MIN_GAP=%llu\n",
                (unsigned long long)start, (unsigned long long)(start + length),
                (unsigned long long)kmax, (unsigned long long)kcount, (unsigned long long)min_gap);
        fprintf(h, "layers=%llu composite_offsets=%llu failures(k*>KMAX)=%llu\n",
                (unsigned long long)layers, (unsigned long long)offsets_total,
                (unsigned long long)failures);
        fprintf(h, "worst k*=%lld at r=%llu gap=%llu c=%llu; log^2 r=%.1f\n", worst_k,
                (unsigned long long)worst_r, (unsigned long long)worst_g,
                (unsigned long long)worst_c, worst_r ? pow(log((double)worst_r), 2) : 0.0);
        fprintf(h, "max k*/log^2 r = %.4f at r=%llu\n", worst_ratio, (unsigned long long)ratio_r);
        fprintf(h, "worst j*=%lld at r=%llu c=%llu; mean j*=%.4f\n", worst_j,
                (unsigned long long)worstj_r, (unsigned long long)worstj_c,
                offsets_total ? (double)(jsum_all / (offsets_total - failures)) : 0.0);
        fprintf(h, "gap,max_kstar\n");
        for (int i = 0; i <= 2000; i++) if (gmax_k[i] > -2) fprintf(h, "%d,%lld\n", i, gmax_k[i]);
        fprintf(h, "jstar,count\n");
        for (int i = 0; i <= JH; i++) if (jhist[i]) fprintf(h, "%d%s,%llu\n", i, i == JH ? "+" : "", (unsigned long long)jhist[i]);
    }
    if (g2) fclose(g2);
    free(P); free(sc); free(bp);
    return failures ? 2 : 0;
}
