/*
 * gbsieve.c  --  seat A4_finite
 *
 * Direct verification of the BINARY Goldbach statement on an interval (START, END]:
 *   for every even N in (START, END] find the least odd prime p with N-p prime.
 *
 * Method (written from scratch, independent of the VPS99 "prime anchor" code):
 *   1. base primes <= isqrt(END)+2 by a simple segmented sieve;
 *   2. odd-only segmented sieve of (START-2*SEGBITS, END):
 *        - primes 3..67      : periodic pre-sieve patterns (ANDed together),
 *        - primes 71..LARGE  : classic per-segment marking with per-thread offsets,
 *        - primes >= LARGE   : global "next hit" offsets, bucketed per segment
 *                              (one pass over all large primes per chunk);
 *   3. Goldbach check: for groups of 256 consecutive even N, AND-NOT the prime bitmap
 *      shifted by p for p = 3,5,7,11,... until every N of the group is covered;
 *   4. inline cross-check: a deterministic 12-base Miller-Rabin (Montgomery) is compared
 *      with the sieve bitmap at the first/last EDGE positions of every segment and at
 *      MRS pseudo-random positions of every segment.
 *
 * Indexing: odd n = 2g+1  <->  g.  A segment starting at even X covers g in [X/2, X/2+SEGBITS),
 * i.e. the odd numbers of (X, X+2*SEGBITS), and the even numbers N = X+2(j+1), j=0..SEGBITS-1,
 * i.e. the evens of (X, X+2*SEGBITS].  N - (2k+1) = X + 2(j-k) + 1  <-> bit j-k.
 *
 * Per block the program prints: a b evens primes chk maxminp argN gsum
 *   primes  = number of primes in (a,b)
 *   chk     = sum over those primes q of mix64(q)  (mod 2^64)   [order independent]
 *   maxminp = max over even N in (a,b] of the least prime p with N-p prime
 *   argN    = the smallest N attaining maxminp
 *   gsum    = sum over the groups {a+2+512i, ..., a+512(i+1)} of (max of least p in the group)
 *
 * Build:  gcc -O2 -march=native -fopenmp -o gbsieve.exe gbsieve.c
 */
#define _CRT_SECURE_NO_WARNINGS
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <immintrin.h>
#include <omp.h>

typedef uint64_t u64;
typedef uint32_t u32;
typedef unsigned __int128 u128;

static void die(const char *m) { fprintf(stderr, "FATAL: %s\n", m); fflush(stderr); exit(2); }

static inline u64 mix64(u64 z) {
    z += 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

/* ------------------------------------------------------------------ */
/* Miller-Rabin, 12 prime bases, Montgomery arithmetic (n < 2^63)      */
/* ------------------------------------------------------------------ */
static inline u64 mmul(u64 a, u64 b, u64 n, u64 ni) {
    u128 t = (u128)a * b;
    u64 m = (u64)t * ni;
    u64 hi = (u64)((t + (u128)m * n) >> 64);
    return hi >= n ? hi - n : hi;
}
static const u32 MRB[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};

static int is_prime_mr(u64 n) {
    if (n < 2) return 0;
    for (int i = 0; i < 12; i++) {
        if (n == MRB[i]) return 1;
        if (n % MRB[i] == 0) return 0;
    }
    u64 d = n - 1;
    int s = __builtin_ctzll(d);
    d >>= s;
    u64 x = n;                       /* Newton: x = n^{-1} mod 2^64 */
    for (int i = 0; i < 6; i++) x *= 2 - n * x;
    u64 ni = 0 - x;
    u64 one = (u64)((((u128)1) << 64) % n);
    u64 r2 = (u64)((u128)one * one % n);
    u64 mone = n - one;
    for (int i = 0; i < 12; i++) {
        u64 b = mmul(MRB[i], r2, n, ni);
        u64 y = one, e = d;
        while (e) {
            if (e & 1) y = mmul(y, b, n, ni);
            b = mmul(b, b, n, ni);
            e >>= 1;
        }
        if (y == one || y == mone) continue;
        int ok = 0;
        for (int r = 1; r < s; r++) {
            y = mmul(y, y, n, ni);
            if (y == mone) { ok = 1; break; }
        }
        if (!ok) return 0;
    }
    return 1;
}

/* naive reference (only used by --selftest) */
static u64 powmod_naive(u64 a, u64 e, u64 n) {
    u64 y = 1 % n; a %= n;
    while (e) { if (e & 1) y = (u64)((u128)y * a % n); a = (u64)((u128)a * a % n); e >>= 1; }
    return y;
}
static int is_prime_naive(u64 n, int nb) {
    if (n < 2) return 0;
    for (int i = 0; i < 12; i++) { if (n == MRB[i]) return 1; if (n % MRB[i] == 0) return 0; }
    u64 d = n - 1; int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < nb; i++) {
        u64 y = powmod_naive(MRB[i], d, n);
        if (y == 1 || y == n - 1) continue;
        int ok = 0;
        for (int r = 1; r < s; r++) { y = (u64)((u128)y * y % n); if (y == n - 1) { ok = 1; break; } }
        if (!ok) return 0;
    }
    return 1;
}
static int is_prime_trial(u64 n) {
    if (n < 2) return 0;
    if (n % 2 == 0) return n == 2;
    for (u64 q = 3; q * q <= n; q += 2) if (n % q == 0) return 0;
    return 1;
}
static int selftest(void) {
    int bad = 0;
    /* psi_9 = psi_10 = psi_11: strong pseudoprime to all prime bases <= 31, composite */
    u64 psi = 3825123056546413051ULL;
    if (is_prime_mr(psi)) { printf("selftest: psi11 reported prime by 12-base MR  BAD\n"); bad++; }
    if (!is_prime_naive(psi, 11)) { printf("selftest: psi11 not a 11-base spsp ?? BAD\n"); bad++; }
    if (is_prime_naive(psi, 12)) { printf("selftest: psi11 passes naive 12 bases BAD\n"); bad++; }
    if (psi != 149491ULL * 747451ULL * 34233211ULL) { printf("selftest: psi11 factorisation BAD\n"); bad++; }
    /* small numbers against trial division */
    for (u64 n = 0; n < 2000000; n++) if (is_prime_mr(n) != is_prime_trial(n)) { bad++; if (bad < 10) printf("selftest small mismatch %llu\n", (unsigned long long)n); }
    /* random 62-bit and near-4e18 odd numbers: Montgomery vs naive */
    u64 s = 12345;
    int np = 0;
    for (int i = 0; i < 400000; i++) {
        s = mix64(s + i);
        u64 n = (i & 1) ? (4000000000000000000ULL + (s % 100000000000ULL)) | 1 : (s >> 2) | 1;
        int a = is_prime_mr(n), b = is_prime_naive(n, 12);
        np += a;
        if (a != b) { bad++; if (bad < 10) printf("selftest mismatch at %llu: mont=%d naive=%d\n", (unsigned long long)n, a, b); }
    }
    printf("selftest: %d mismatches (400000 random numbers, %d primes among them; 2e6 small numbers vs trial division; psi11 checks)\n", bad, np);
    return bad;
}

/* ------------------------------------------------------------------ */
/* base primes                                                         */
/* ------------------------------------------------------------------ */
static u32 tiny[7000];
static int ntiny;

static void make_tiny(void) {
    static unsigned char c[65536];
    memset(c, 0, sizeof c);
    for (u32 i = 2; i < 256; i++) if (!c[i]) for (u32 j = i * i; j < 65536; j += i) c[j] = 1;
    ntiny = 0;
    for (u32 i = 3; i < 65536; i += 2) if (!c[i]) tiny[ntiny++] = i;
}

#define BSB (1u << 21) /* bits per base segment */
static void sieve_base_seg(u64 g0, u64 nbits, u64 *bits) {
    memset(bits, 0, ((nbits + 63) >> 6) * 8);
    for (int i = 0; i < ntiny; i++) {
        u64 p = tiny[i];
        u64 gs = (p * p - 1) / 2;
        if (gs >= g0 + nbits) break;
        u64 h = (p - 1) / 2, r = g0 % p;
        u64 f = g0 + (h >= r ? h - r : h + p - r);
        if (f < gs) f = gs;
        for (u64 g = f - g0; g < nbits; g += p) bits[g >> 6] |= 1ULL << (g & 63);
    }
    if (g0 == 0) bits[0] |= 1; /* n = 1 */
}

/* all odd primes <= lim (lim < 2^32) */
static u32 *gen_base(u64 lim, u64 *cnt_out) {
    if (lim >= 4294836225ULL) die("base limit too large");
    u64 G = (lim - 1) / 2 + 1; /* g = 0..G-1 */
    u64 nseg = (G + BSB - 1) / BSB;
    u64 *cnt = (u64 *)calloc(nseg + 1, 8);
    #pragma omp parallel
    {
        u64 *bits = (u64 *)malloc((BSB / 64) * 8);
        #pragma omp for schedule(dynamic, 8)
        for (long long s = 0; s < (long long)nseg; s++) {
            u64 g0 = (u64)s * BSB, nb = (g0 + BSB <= G) ? BSB : G - g0;
            sieve_base_seg(g0, nb, bits);
            u64 c = 0;
            for (u64 g = 0; g < nb; g++) c += !((bits[g >> 6] >> (g & 63)) & 1);
            cnt[s + 1] = c;
        }
        free(bits);
    }
    for (u64 s = 0; s < nseg; s++) cnt[s + 1] += cnt[s];
    u64 total = cnt[nseg];
    u32 *pr = (u32 *)malloc((total + 16) * 4);
    if (!pr) die("malloc base primes");
    #pragma omp parallel
    {
        u64 *bits = (u64 *)malloc((BSB / 64) * 8);
        #pragma omp for schedule(dynamic, 8)
        for (long long s = 0; s < (long long)nseg; s++) {
            u64 g0 = (u64)s * BSB, nb = (g0 + BSB <= G) ? BSB : G - g0;
            sieve_base_seg(g0, nb, bits);
            u64 k = cnt[s];
            for (u64 g = 0; g < nb; g++) if (!((bits[g >> 6] >> (g & 63)) & 1)) pr[k++] = (u32)(2 * (g0 + g) + 1);
            if (k != cnt[s + 1]) die("base sieve pass mismatch");
        }
        free(bits);
    }
    free(cnt);
    *cnt_out = total;
    return pr;
}

static u64 isqrt64(u64 n) {
    u64 r = (u64)__builtin_sqrtl((long double)n);
    while ((u128)r * r > n) r--;
    while ((u128)(r + 1) * (r + 1) <= n) r++;
    return r;
}

/* ------------------------------------------------------------------ */
/* buckets                                                             */
/* ------------------------------------------------------------------ */
typedef struct { u32 *d; u32 n, cap; } Bkt;
static inline void bk_push(Bkt *b, u32 v) {
    if (__builtin_expect(b->n == b->cap, 0)) {
        b->cap = b->cap ? b->cap + (b->cap >> 2) + 1024 : 2048;
        b->d = (u32 *)realloc(b->d, (size_t)b->cap * 4);
        if (!b->d) die("bucket realloc");
    }
    b->d[b->n++] = v;
}

typedef struct { u64 cnt, chk, gsum, mrn, mrbad, nfail, argN; u32 maxp; } SegStat;

/* ------------------------------------------------------------------ */
/* globals                                                             */
/* ------------------------------------------------------------------ */
static int SEGSHIFT = 21;
static u64 SEGBITS, SEGWORDS;
static int T = 16;

#define NPAT 7
static const u32 PATP[NPAT][5] = {{3, 5, 7, 11, 13}, {17, 19, 23, 0, 0}, {29, 31, 0, 0, 0}, {37, 41, 0, 0, 0},
                                  {43, 47, 0, 0, 0}, {53, 59, 0, 0, 0}, {61, 67, 0, 0, 0}};
static u64 *pat[NPAT];
static u64 patper[NPAT];
#define FIRST_SMALL 71

static void build_patterns(void) {
    for (int k = 0; k < NPAT; k++) {
        u64 M = 1;
        for (int i = 0; i < 5 && PATP[k][i]; i++) M *= PATP[k][i];
        patper[k] = M;
        pat[k] = (u64 *)_mm_malloc((M + SEGWORDS + 8) * 8, 64);
        if (!pat[k]) die("pattern alloc");
        for (u64 w = 0; w < M; w++) pat[k][w] = ~0ULL;
        for (int i = 0; i < 5 && PATP[k][i]; i++) {
            u64 q = PATP[k][i];
            for (u64 g = (q - 1) / 2; g < 64 * M; g += q) pat[k][g >> 6] &= ~(1ULL << (g & 63));
        }
        for (u64 w = M; w < M + SEGWORDS + 8; w++) pat[k][w] = pat[k][w - M];
    }
}

static u32 *sp;      /* small primes  FIRST_SMALL <= p < LARGE */
static u64 nsp;
static u32 *lp;      /* large primes  p >= LARGE */
static u32 *loff;    /* next hit of lp[i], as odd-index relative to the current chunk start */
static u64 nlp;
static Bkt *bk;      /* [T][chunksegs] */
static u64 CHUNKSEGS = 128;
static u32 *klist;   /* k with 2k+1 an odd prime <= PMAX */
static u32 *kwb;     /* words back  = ceil(k/64) */
static u32 *kr;      /* right shift = (64 - k%64) % 64 */
static int nk;
static int MRS = 64, EDGE = 32;

#define MAXFAIL 4096
static u64 faillist[MAXFAIL];
static u64 nfail_glob = 0;
static u64 badlist[64];
static u64 nbad_glob = 0;

static double tph1 = 0, tph2a = 0, tph2b = 0;

/* phase 1: distribute the hits of the large primes of one chunk (C odd-indices) into buckets */
static void phase1(u64 C) {
    const u64 PB = 1 << 15;
    long long nblk = (long long)((nlp + PB - 1) / PB);
    u64 segmask = SEGBITS - 1;
    #pragma omp parallel num_threads(T)
    {
        Bkt *my = bk + (u64)omp_get_thread_num() * CHUNKSEGS;
        #pragma omp for schedule(dynamic, 1)
        for (long long b = 0; b < nblk; b++) {
            u64 lo = (u64)b * PB, hi = lo + PB;
            if (hi > nlp) hi = nlp;
            for (u64 i = lo; i < hi; i++) {
                u64 o = loff[i];
                if (o < C) {
                    u64 p = lp[i];
                    do {
                        bk_push(&my[o >> SEGSHIFT], (u32)(o & segmask));
                        o += p;
                    } while (o < C);
                }
                loff[i] = (u32)(o - C);
            }
        }
    }
}

/* phase 2a: sieve the nseg segments of the chunk starting at odd-index gchunk into chunkbm */
static void phase2a(u64 gchunk, u64 nseg, u64 *chunkbm, SegStat *st) {
    const u64 RUN = 4;
    long long nrun = (long long)((nseg + RUN - 1) / RUN);
    #pragma omp parallel num_threads(T)
    {
        u32 *so = (u32 *)malloc((nsp + 1) * 4);
        if (!so) die("so alloc");
        #pragma omp for schedule(dynamic, 1)
        for (long long run = 0; run < nrun; run++) {
            u64 s0 = (u64)run * RUN, s1 = s0 + RUN;
            if (s1 > nseg) s1 = nseg;
            u64 g0 = gchunk + s0 * SEGBITS;
            for (u64 j = 0; j < nsp; j++) {
                u32 p = sp[j];
                u32 h = (p - 1) / 2, r = (u32)(g0 % p);
                so[j] = h >= r ? h - r : h + p - r;
            }
            for (u64 s = s0; s < s1; s++) {
                u64 *seg = chunkbm + s * SEGWORDS;
                u64 gseg = gchunk + s * SEGBITS;
                u64 W0 = gseg >> 6;
                const u64 *q0 = pat[0] + W0 % patper[0], *q1 = pat[1] + W0 % patper[1], *q2 = pat[2] + W0 % patper[2],
                          *q3 = pat[3] + W0 % patper[3], *q4 = pat[4] + W0 % patper[4], *q5 = pat[5] + W0 % patper[5],
                          *q6 = pat[6] + W0 % patper[6];
                for (u64 i = 0; i < SEGWORDS; i++) seg[i] = q0[i] & q1[i] & q2[i] & q3[i] & q4[i] & q5[i] & q6[i];
                /* small primes */
                const u32 sb = (u32)SEGBITS;
                for (u64 j = 0; j < nsp; j++) {
                    u32 p = sp[j], o = so[j];
                    while (o < sb) {
                        seg[o >> 6] &= ~(1ULL << (o & 63));
                        o += p;
                    }
                    so[j] = o - sb;
                }
                /* large primes via buckets */
                for (int t = 0; t < T; t++) {
                    Bkt *b = &bk[(u64)t * CHUNKSEGS + s];
                    const u32 *d = b->d;
                    u32 n = b->n;
                    for (u32 i = 0; i < n; i++) {
                        u32 e = d[i];
                        seg[e >> 6] &= ~(1ULL << (e & 63));
                    }
                    b->n = 0;
                }
                /* statistics */
                u64 cnt = 0, chk = 0;
                for (u64 w = 0; w < SEGWORDS; w++) {
                    u64 x = seg[w];
                    cnt += (u64)__builtin_popcountll(x);
                    u64 nb = 2 * (gseg + 64 * w) + 1;
                    while (x) {
                        chk += mix64(nb + 2 * (u64)__builtin_ctzll(x));
                        x &= x - 1;
                    }
                }
                /* Miller-Rabin cross-check of the bitmap */
                u64 mrn = 0, mrbad = 0;
                for (int i = 0; i < 2 * EDGE + MRS; i++) {
                    u64 pos;
                    if (i < EDGE) pos = (u64)i;
                    else if (i < 2 * EDGE) pos = SEGBITS - 1 - (u64)(i - EDGE);
                    else pos = mix64(gseg * 0x100000001b3ULL + (u64)i) & (SEGBITS - 1);
                    u64 n = 2 * (gseg + pos) + 1;
                    int bit = (int)((seg[pos >> 6] >> (pos & 63)) & 1);
                    int pr = is_prime_mr(n);
                    mrn++;
                    if (bit != pr) {
                        mrbad++;
                        #pragma omp critical(badl)
                        {
                            if (nbad_glob < 64) badlist[nbad_glob] = n;
                            nbad_glob++;
                        }
                    }
                }
                st[s].cnt = cnt; st[s].chk = chk; st[s].mrn = mrn; st[s].mrbad = mrbad;
            }
        }
        free(so);
    }
}

/* phase 2b: Goldbach minimal-prime check for the even numbers of each segment.
 * bm = [prefix segment | chunk];  Xchunk = even start of the chunk. */
static void phase2b(const u64 *bm, u64 Xchunk, u64 nseg, SegStat *st) {
    #pragma omp parallel for schedule(dynamic, 2) num_threads(T)
    for (long long s = 0; s < (long long)nseg; s++) {
        u64 Xseg = Xchunk + 2 * (u64)s * SEGBITS;
        const u64 *wseg = bm + SEGWORDS + (u64)s * SEGWORDS;
        u64 gsum = 0, argN = 0, nf = 0;
        u32 maxp = 0;
        const __m256i ones = _mm256_set1_epi64x(-1);
        u64 ngrp = SEGBITS / 256;
        for (u64 grp = 0; grp < ngrp; grp++) {
            const u64 *wg = wseg + grp * 4;
            __m256i unc = ones;
            int ki;
            for (ki = 0; ki < nk; ki++) {
                const u64 *w = wg - kwb[ki];
                __m128i cr = _mm_cvtsi32_si128((int)kr[ki]);
                __m128i cl = _mm_cvtsi32_si128(64 - (int)kr[ki]);
                __m256i a = _mm256_loadu_si256((const __m256i *)w);
                __m256i b = _mm256_loadu_si256((const __m256i *)(w + 1));
                __m256i v = _mm256_or_si256(_mm256_srl_epi64(a, cr), _mm256_sll_epi64(b, cl));
                __m256i nu = _mm256_andnot_si256(v, unc);
                if (_mm256_testz_si256(nu, nu)) break;
                unc = nu;
            }
            u64 tmp[4];
            _mm256_storeu_si256((__m256i *)tmp, unc);
            if (ki < nk) {
                u32 p = 2 * klist[ki] + 1;
                gsum += p;
                if (p > maxp) {
                    maxp = p;
                    u64 i = 0;
                    for (int q = 0; q < 4; q++) if (tmp[q]) { i = 64 * (u64)q + (u64)__builtin_ctzll(tmp[q]); break; }
                    argN = Xseg + 2 * (grp * 256 + i + 1);
                }
            } else {
                for (int q = 0; q < 4; q++) {
                    u64 x = tmp[q];
                    while (x) {
                        u64 i = 64 * (u64)q + (u64)__builtin_ctzll(x);
                        x &= x - 1;
                        nf++;
                        #pragma omp critical(faill)
                        {
                            if (nfail_glob < MAXFAIL) faillist[nfail_glob] = Xseg + 2 * (grp * 256 + i + 1);
                            nfail_glob++;
                        }
                    }
                }
            }
        }
        st[s].gsum = gsum; st[s].maxp = maxp; st[s].argN = argN; st[s].nfail = nf;
    }
}

static u64 parse_u64(const char *s) {
    /* accepts decimal, or forms like 4e18 handled by caller scripts; here: plain decimal, optional H+ prefix */
    u64 base = 0;
    if (s[0] == 'H' && s[1] == '+') { base = 4000000000000000000ULL; s += 2; }
    else if (s[0] == 'H' && s[1] == 0) return 4000000000000000000ULL;
    return base + strtoull(s, NULL, 10);
}

int main(int argc, char **argv) {
    u64 START = 4000000000000000000ULL, nblocks = 133, blocksegs = 4, pmax = 1000000;
    int largemul = 2;
    double maxsec = 1e30;
    const char *sumfile = NULL;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--selftest")) { return selftest() ? 1 : 0; }
        else if (i + 1 >= argc) die("missing argument value");
        else if (!strcmp(argv[i], "--start")) START = parse_u64(argv[++i]);
        else if (!strcmp(argv[i], "--nblocks")) nblocks = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "--blocksegs")) blocksegs = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "--chunksegs")) CHUNKSEGS = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "--segshift")) SEGSHIFT = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--threads")) T = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--mrs")) MRS = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--edge")) EDGE = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--pmax")) pmax = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "--maxsec")) maxsec = atof(argv[++i]);
        else if (!strcmp(argv[i], "--sum")) sumfile = argv[++i];
        else if (!strcmp(argv[i], "--largemul")) largemul = atoi(argv[++i]);
        else die("unknown option");
    }
    if (T < 1 || T > 16) die("threads must be 1..16");
    if (SEGSHIFT < 16 || SEGSHIFT > 24) die("segshift 16..24");
    SEGBITS = 1ULL << SEGSHIFT;
    SEGWORDS = SEGBITS / 64;
    omp_set_num_threads(T);
    double t0 = omp_get_wtime();

    u64 totsegs = nblocks * blocksegs;
    u64 END = START + 2 * SEGBITS * totsegs;
    if (START % 128) die("START must be a multiple of 128");
    if (END < START || END >= (1ULL << 62)) die("range too large (need END < 2^62)");
    if (pmax + 1024 >= 2 * SEGBITS) die("pmax too large for the look-back segment");
    if (CHUNKSEGS * SEGBITS > (1ULL << 30)) die("chunk too large (need chunksegs*SEGBITS <= 2^30)");
    u64 LIM = isqrt64(END) + 2;
    if (START < 2 * SEGBITS + 4 * LIM) die("START too small for this program");
    if (EDGE * 2 > (int)SEGBITS) die("edge");
    u64 LARGE = (u64)largemul * SEGBITS;

    printf("# gbsieve: START=%llu END=%llu (END-START=%llu) blocks=%llu x %llu segs of 2^%d odd bits; chunk=%llu segs; threads=%d\n",
           (unsigned long long)START, (unsigned long long)END, (unsigned long long)(END - START), (unsigned long long)nblocks,
           (unsigned long long)blocksegs, SEGSHIFT, (unsigned long long)CHUNKSEGS, T);

    make_tiny();
    u64 nbase;
    u32 *base = gen_base(LIM, &nbase);
    double t1 = omp_get_wtime();
    printf("# base primes: %llu odd primes <= %llu (largest %u)  [%.2fs]\n", (unsigned long long)nbase, (unsigned long long)LIM,
           base[nbase - 1], t1 - t0);
    if ((u64)base[nbase - 1] * base[nbase - 1] > END && nbase >= 2 && (u64)base[nbase - 2] * base[nbase - 2] > END) { /* fine */ }
    if (LIM >= 2000000000ULL) {
        /* sanity: pi(2e9) = 98222287 including the prime 2 */
        u64 c = 0;
        #pragma omp parallel for reduction(+ : c)
        for (long long i = 0; i < (long long)nbase; i++) c += base[i] <= 2000000000u;
        printf("# check: odd primes <= 2e9 : %llu (expected 98222286)%s\n", (unsigned long long)c, c == 98222286ULL ? " OK" : " MISMATCH");
        if (c != 98222286ULL) die("pi(2e9) check failed");
    }
    /* split primes */
    u64 i0 = 0, i1;
    while (i0 < nbase && base[i0] < FIRST_SMALL) i0++;
    i1 = i0;
    while (i1 < nbase && base[i1] < LARGE) i1++;
    sp = base + i0; nsp = i1 - i0;
    lp = base + i1; nlp = nbase - i1;
    /* Goldbach prime list */
    nk = 0;
    klist = (u32 *)malloc(nbase < 200000 ? (nbase + 1) * 4 : 800000);
    for (u64 i = 0; i < nbase && base[i] <= pmax && nk < 199999; i++) klist[nk++] = (base[i] - 1) / 2;
    kwb = (u32 *)malloc((size_t)(nk + 1) * 4);
    kr = (u32 *)malloc((size_t)(nk + 1) * 4);
    for (int i = 0; i < nk; i++) { kwb[i] = (klist[i] + 63) / 64; kr[i] = (64 - klist[i] % 64) % 64; }
    build_patterns();

    /* large-prime offsets relative to the pre-chunk start */
    u64 gpre = START / 2 - SEGBITS;
    loff = (u32 *)malloc((nlp + 16) * 4);
    if (!loff) die("malloc loff");
    #pragma omp parallel for schedule(static)
    for (long long i = 0; i < (long long)nlp; i++) {
        u64 p = lp[i], h = (p - 1) / 2, r = gpre % p;
        loff[i] = (u32)(h >= r ? h - r : h + p - r);
    }
    bk = (Bkt *)calloc((size_t)T * CHUNKSEGS, sizeof(Bkt));
    u64 *bm = (u64 *)_mm_malloc((SEGWORDS * (CHUNKSEGS + 1) + 16) * 8, 64);
    if (!bm || !bk) die("alloc bitmap");
    memset(bm, 0, (SEGWORDS * (CHUNKSEGS + 1) + 16) * 8);
    u64 *chunkbm = bm + SEGWORDS;
    SegStat *st = (SegStat *)calloc(CHUNKSEGS, sizeof(SegStat));
    double t2 = omp_get_wtime();
    printf("# small primes: %llu in [%d,%llu); large primes: %llu; goldbach primes: %d (<= %llu)  [setup %.2fs]\n",
           (unsigned long long)nsp, FIRST_SMALL, (unsigned long long)LARGE, (unsigned long long)nlp, nk, (unsigned long long)pmax, t2 - t1);
    fflush(stdout);

    /* pre-chunk: one segment (START-2*SEGBITS, START) */
    phase1(SEGBITS);
    phase2a(gpre, 1, chunkbm, st);
    u64 pre_mrn = st[0].mrn, pre_bad = st[0].mrbad;
    memcpy(bm, chunkbm, SEGWORDS * 8);

    FILE *fs = sumfile ? fopen(sumfile, "w") : NULL;
    if (sumfile && !fs) die("cannot open summary file");

    u64 segdone = 0, blkidx = 0;
    /* block accumulators */
    u64 b_cnt = 0, b_chk = 0, b_gsum = 0, b_arg = 0, b_segs = 0, b_mrn = 0, b_bad = 0, b_fail = 0;
    u32 b_max = 0;
    /* totals */
    u64 g_cnt = 0, g_chk = 0, g_gsum = 0, g_arg = 0, g_mrn = pre_mrn, g_bad = pre_bad, g_fail = 0, g_evens = 0;
    u32 g_max = 0;
    int stopped = 0;
    while (segdone < totsegs) {
        u64 nseg = totsegs - segdone;
        if (nseg > CHUNKSEGS) nseg = CHUNKSEGS;
        u64 Xchunk = START + 2 * SEGBITS * segdone;
        double ta = omp_get_wtime();
        phase1(nseg * SEGBITS);
        double tb = omp_get_wtime();
        phase2a(Xchunk / 2, nseg, chunkbm, st);
        double tc = omp_get_wtime();
        phase2b(bm, Xchunk, nseg, st);
        double td = omp_get_wtime();
        tph1 += tb - ta; tph2a += tc - tb; tph2b += td - tc;
        for (u64 s = 0; s < nseg; s++) {
            b_cnt += st[s].cnt; b_chk += st[s].chk; b_gsum += st[s].gsum; b_mrn += st[s].mrn; b_bad += st[s].mrbad; b_fail += st[s].nfail;
            if (st[s].maxp > b_max) { b_max = st[s].maxp; b_arg = st[s].argN; }
            b_segs++;
            if (b_segs == blocksegs) {
                u64 a = START + 2 * SEGBITS * blocksegs * blkidx, b = a + 2 * SEGBITS * blocksegs;
                u64 ev = SEGBITS * blocksegs;
                printf("BLK %llu %llu %llu %llu %llu %016llx %u %llu %llu  mr=%llu bad=%llu fail=%llu t=%.1f\n", (unsigned long long)blkidx,
                       (unsigned long long)a, (unsigned long long)b, (unsigned long long)ev, (unsigned long long)b_cnt,
                       (unsigned long long)b_chk, b_max, (unsigned long long)b_arg, (unsigned long long)b_gsum,
                       (unsigned long long)b_mrn, (unsigned long long)b_bad, (unsigned long long)b_fail, omp_get_wtime() - t0);
                if (fs) {
                    fprintf(fs, "BLK %llu %llu %llu %llu %016llx %u %llu %llu\n", (unsigned long long)a, (unsigned long long)b,
                            (unsigned long long)ev, (unsigned long long)b_cnt, (unsigned long long)b_chk, b_max,
                            (unsigned long long)b_arg, (unsigned long long)b_gsum);
                    fflush(fs);
                }
                g_cnt += b_cnt; g_chk += b_chk; g_gsum += b_gsum; g_mrn += b_mrn; g_bad += b_bad; g_fail += b_fail; g_evens += ev;
                if (b_max > g_max) { g_max = b_max; g_arg = b_arg; }
                b_cnt = b_chk = b_gsum = b_arg = b_segs = b_mrn = b_bad = b_fail = 0; b_max = 0;
                blkidx++;
            }
        }
        fflush(stdout);
        memcpy(bm, chunkbm + (nseg - 1) * SEGWORDS, SEGWORDS * 8);
        segdone += nseg;
        if (b_segs == 0 && omp_get_wtime() - t0 > maxsec && segdone < totsegs) { stopped = 1; break; }
    }
    double tend = omp_get_wtime();
    u64 Eend = START + 2 * SEGBITS * blocksegs * blkidx;
    for (u64 i = 0; i < nbad_glob && i < 64; i++) printf("MRMISMATCH %llu\n", (unsigned long long)badlist[i]);
    for (u64 i = 0; i < nfail_glob && i < MAXFAIL; i++) printf("NOGOLDBACH_UPTO_PMAX %llu\n", (unsigned long long)faillist[i]);
    printf("# phases: bucket-fill %.2fs  sieve+stats+MR %.2fs  goldbach %.2fs\n", tph1, tph2a, tph2b);
    printf("TOTAL %llu %llu %llu %llu %016llx %u %llu %llu  mr=%llu bad=%llu fail=%llu blocks=%llu%s wall=%.2fs (sieve loop %.2fs, %.3e integers/s)\n",
           (unsigned long long)START, (unsigned long long)Eend, (unsigned long long)g_evens, (unsigned long long)g_cnt,
           (unsigned long long)g_chk, g_max, (unsigned long long)g_arg, (unsigned long long)g_gsum, (unsigned long long)g_mrn,
           (unsigned long long)g_bad, (unsigned long long)g_fail, (unsigned long long)blkidx, stopped ? " (stopped by --maxsec)" : "",
           tend - t0, tend - t2, (double)(Eend - START) / (tend - t2));
    if (fs) {
        fprintf(fs, "TOTAL %llu %llu %llu %llu %016llx %u %llu %llu\n", (unsigned long long)START, (unsigned long long)Eend,
                (unsigned long long)g_evens, (unsigned long long)g_cnt, (unsigned long long)g_chk, g_max, (unsigned long long)g_arg,
                (unsigned long long)g_gsum);
        fprintf(fs, "STATUS mr_checks=%llu mr_mismatch=%llu goldbach_fail=%llu\n", (unsigned long long)g_mrn, (unsigned long long)g_bad,
                (unsigned long long)g_fail);
        fclose(fs);
    }
    if (g_bad == 0 && g_fail == 0 && nbad_glob == 0 && nfail_glob == 0)
        printf("RESULT OK: every even N in (%llu, %llu] is a sum of two primes, least prime <= %u; sieve/MR mismatches: 0\n",
               (unsigned long long)START, (unsigned long long)Eend, g_max);
    else
        printf("RESULT NOT CLEAN: mr_mismatch=%llu goldbach_fail=%llu\n", (unsigned long long)(g_bad > nbad_glob ? g_bad : nbad_glob),
               (unsigned long long)g_fail);
    return (g_bad == 0 && g_fail == 0 && nbad_glob == 0 && nfail_glob == 0) ? 0 : 1;
}
