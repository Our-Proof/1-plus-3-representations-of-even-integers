/*
 * gbverify.c  --  seat A4_finite  --  INDEPENDENT second implementation (slow, simple).
 *
 * Purpose: recompute, with completely different logic, the per-block summaries that
 * gbsieve.c prints, so that the two programs can be compared line by line.
 *
 *   gbsieve.c : bit-packed bucket sieve with ALL primes up to sqrt(END) ~ 2e9,
 *               AVX2 group test, Montgomery Miller-Rabin only as a sampler.
 *   gbverify.c: byte array, trial sieve with the primes below 2^20 only, then EVERY
 *               survivor is decided by a 12-base strong-probable-prime test done with
 *               plain 128-bit "%" arithmetic (deterministic for n < 3.3e24, Sorenson-Webster),
 *               and the Goldbach search is a scalar loop over p = 3,5,7,11,... for each N.
 *
 * No code is shared between the two files except the definition of the checksum
 * (the standard splitmix64 finaliser), which is part of the output format.
 *
 * Output line per block (a, b]:   BLK a b evens primes chk maxminp argN gsum
 *
 * Usage: gbverify START NBLOCKS [BLKLEN=16777216] [THREADS=16] [HISTFILE]
 *        START may be written as H+<offset> with H = 4e18.
 * Build: gcc -O2 -march=native -fopenmp -o gbverify.exe gbverify.c
 */
#define _CRT_SECURE_NO_WARNINGS
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>

typedef unsigned long long ull;
typedef unsigned __int128 u128;

#define LOOK 131072ULL   /* look-back window for N - p ; primes p < LOOK are tried */
#define SLIM 1048576     /* trial sieve bound 2^20 */

static ull mixer(ull z) {
    z += 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static ull mulmod(ull a, ull b, ull n) { return (ull)((u128)a * b % n); }

static ull powmod(ull a, ull e, ull n) {
    ull r = 1;
    a %= n;
    while (e) {
        if (e & 1) r = mulmod(r, a, n);
        a = mulmod(a, a, n);
        e >>= 1;
    }
    return r;
}

/* strong probable prime test to base a; n odd, n > a */
static int sprp(ull n, ull a) {
    ull d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    ull x = powmod(a, d, n);
    if (x == 1 || x == n - 1) return 1;
    for (int i = 1; i < s; i++) {
        x = mulmod(x, x, n);
        if (x == n - 1) return 1;
        if (x == 1) return 0;
    }
    return 0;
}

static const ull BASES[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};

/* n odd, n > 2^40, without prime factor below 2^20 */
static int is_prime12(ull n) {
    for (int i = 0; i < 12; i++) if (!sprp(n, BASES[i])) return 0;
    return 1;
}

static unsigned *sprimes; /* odd primes < SLIM */
static int nsprimes;
static int nlookp;        /* number of odd primes < LOOK */

typedef struct { ull a, b, evens, primes, chk, argN, gsum, fails; unsigned maxp; ull mrtests; } Stat;

static void do_block(ull a, ull len, unsigned char *c, Stat *o, ull *hist) {
    ull lo = a - LOOK;
    size_t m = (size_t)((len + LOOK) / 2); /* odd numbers lo+1, lo+3, ..., a+len-1 */
    memset(c, 1, m);
    for (int k = 0; k < nsprimes; k++) {
        ull q = sprimes[k];
        ull f = (lo / q + 1) * q; /* smallest multiple of q exceeding lo */
        if ((f & 1) == 0) f += q; /* odd multiple */
        for (ull i = (f - lo - 1) / 2; i < m; i += q) c[i] = 0;
    }
    ull mr = 0;
    for (size_t i = 0; i < m; i++)
        if (c[i]) { c[i] = (unsigned char)is_prime12(lo + 1 + 2 * (ull)i); mr++; }
    ull cnt = 0, chk = 0;
    for (size_t i = (size_t)(LOOK / 2); i < m; i++)
        if (c[i]) { cnt++; chk += mixer(lo + 1 + 2 * (ull)i); }
    ull gsum = 0, argN = 0, fails = 0;
    unsigned maxp = 0, gmax = 0;
    for (ull N = a + 2; N <= a + len; N += 2) {
        ull h = (N - lo) / 2;
        unsigned mp = 0;
        int j;
        for (j = 0; j < nlookp; j++) {
            unsigned p = sprimes[j];
            if (c[h - (p + 1) / 2]) { mp = p; break; }
        }
        if (!mp) { fails++; printf("NOGOLDBACH_BELOW_LOOK %llu\n", N); }
        else hist[j]++;
        if (mp > maxp) { maxp = mp; argN = N; }
        if (mp > gmax) gmax = mp;
        if ((N - a) % 512 == 0) { gsum += gmax; gmax = 0; }
    }
    o->a = a; o->b = a + len; o->evens = len / 2; o->primes = cnt; o->chk = chk; o->maxp = maxp; o->argN = argN;
    o->gsum = gsum; o->fails = fails; o->mrtests = mr;
}

static ull parse(const char *s) {
    if (s[0] == 'H' && s[1] == '+') return 4000000000000000000ULL + strtoull(s + 2, NULL, 10);
    if (s[0] == 'H' && s[1] == 0) return 4000000000000000000ULL;
    return strtoull(s, NULL, 10);
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: gbverify START NBLOCKS [BLKLEN] [THREADS] [HISTFILE]\n"); return 2; }
    ull START = parse(argv[1]);
    long long nblk = atoll(argv[2]);
    ull len = argc > 3 ? strtoull(argv[3], NULL, 10) : 16777216ULL;
    int T = argc > 4 ? atoi(argv[4]) : 16;
    const char *histfile = argc > 5 ? argv[5] : NULL;
    if (T < 1 || T > 16) { fprintf(stderr, "threads 1..16\n"); return 2; }
    if (START % 512 || len % 512 || START < (1ULL << 42)) { fprintf(stderr, "START and BLKLEN must be multiples of 512, START >= 2^42\n"); return 2; }
    if (START + (ull)nblk * len >= (1ULL << 62)) { fprintf(stderr, "range too large\n"); return 2; }
    double t0 = omp_get_wtime();
    /* odd primes below 2^20 */
    unsigned char *e = (unsigned char *)calloc(SLIM, 1);
    for (unsigned i = 2; i < 1024; i++) if (!e[i]) for (unsigned j = i * i; j < SLIM; j += i) e[j] = 1;
    sprimes = (unsigned *)malloc(90000 * sizeof(unsigned));
    nsprimes = 0; nlookp = 0;
    for (unsigned i = 3; i < SLIM; i += 2) if (!e[i]) { sprimes[nsprimes++] = i; if (i < LOOK) nlookp++; }
    free(e);
    if (nsprimes != 82024) { fprintf(stderr, "pi(2^20)-1 = %d, expected 82024\n", nsprimes); return 2; }
    Stat *st = (Stat *)calloc((size_t)nblk, sizeof(Stat));
    ull *H = (ull *)calloc((size_t)nlookp + 1, sizeof(ull));
    #pragma omp parallel num_threads(T)
    {
        unsigned char *c = (unsigned char *)malloc((size_t)((len + LOOK) / 2) + 64);
        ull *hist = (ull *)calloc((size_t)nlookp + 1, sizeof(ull));
        #pragma omp for schedule(dynamic, 1)
        for (long long b = 0; b < nblk; b++) do_block(START + (ull)b * len, len, c, &st[b], hist);
        #pragma omp critical
        for (int j = 0; j < nlookp; j++) H[j] += hist[j];
        free(c); free(hist);
    }
    ull g_ev = 0, g_pr = 0, g_chk = 0, g_gs = 0, g_arg = 0, g_fail = 0, g_mr = 0;
    unsigned g_max = 0;
    for (long long b = 0; b < nblk; b++) {
        printf("BLK %llu %llu %llu %llu %016llx %u %llu %llu\n", st[b].a, st[b].b, st[b].evens, st[b].primes, st[b].chk, st[b].maxp, st[b].argN, st[b].gsum);
        g_ev += st[b].evens; g_pr += st[b].primes; g_chk += st[b].chk; g_gs += st[b].gsum; g_fail += st[b].fails; g_mr += st[b].mrtests;
        if (st[b].maxp > g_max) { g_max = st[b].maxp; g_arg = st[b].argN; }
    }
    printf("TOTAL %llu %llu %llu %llu %016llx %u %llu %llu\n", START, START + (ull)nblk * len, g_ev, g_pr, g_chk, g_max, g_arg, g_gs);
    printf("STATUS goldbach_fail=%llu full_12base_tests=%llu wall=%.1fs threads=%d\n", g_fail, g_mr, omp_get_wtime() - t0, T);
    if (histfile) {
        FILE *f = fopen(histfile, "w");
        if (f) {
            ull tot = 0; long double sum = 0;
            for (int j = 0; j < nlookp; j++) { tot += H[j]; sum += (long double)H[j] * sprimes[j]; }
            fprintf(f, "# histogram of the least prime p with N-p prime, even N in (%llu, %llu]\n", START, START + (ull)nblk * len);
            /* (double) cast: the MinGW/UCRT printf does not format long double with %Lf correctly */
            fprintf(f, "# evens=%llu mean_least_p=%.4f\n# p count\n", tot, tot ? (double)(sum / tot) : 0.0);
            for (int j = 0; j < nlookp; j++) if (H[j]) fprintf(f, "%u %llu\n", sprimes[j], H[j]);
            fclose(f);
        }
    }
    return g_fail ? 1 : 0;
}
