// A7_new_routes: histogram of maximal runs of consecutive ODD numbers t in [3, Y] with Omega(t) >= 3
// (i.e. t not prime and not a product of two primes).  Used for Theorem W3 of REPORT.md.
//
// build:  /c/msys64/ucrt64/bin/gcc -O2 -march=native -fopenmp -o p2runs.exe p2runs.c -lm
// run:    OMP_NUM_THREADS=4 ./p2runs.exe 1000000000000 > p2runs_1e12.txt
//
// Method: segmented sieve over odd numbers.  For every prime power q = p^k <= Y (p odd, p <= sqrt(Y))
// every odd multiple of q gets  cnt += 1,  lg += round(32*log2(p)).  Afterwards
//   Omega(n) = cnt + [ 32*log2(n) - lg > 320 ]      (a leftover cofactor is 1 or a prime > sqrt(Y) >= 2^10;
// rounding error <= 0.5 per increment, at most 43 increments, so |error| <= 22 << 320.)
// cnt (<= 31) and lg (<= 2047) are packed into one uint16:  val += (1<<11) + lp.
// Self-test: for the first 10^6 odd numbers the result is compared with trial-division Omega.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>

#define SEG (1u << 19)          // odd numbers per segment
#define MAXRUN 4096

static uint32_t *primes; static int nprimes;

static int omega_td(uint64_t n) { int c = 0; for (uint64_t p = 2; p * p <= n; p++) while (n % p == 0) { n /= p; c++; } if (n > 1) c++; return c; }

int main(int argc, char **argv) {
    uint64_t Y = (argc > 1) ? strtoull(argv[1], 0, 10) : 1000000000000ULL;
    if (Y > (1ULL << 44)) { fprintf(stderr, "Y too large for the packing\n"); return 1; }
    uint32_t R = (uint32_t)sqrtl((long double)Y) + 2;
    // simple sieve for primes <= R
    char *is = (char *)calloc(R + 1, 1); primes = (uint32_t *)malloc(sizeof(uint32_t) * (R / 2 + 10)); nprimes = 0;
    for (uint32_t i = 2; i <= R; i++) { if (!is[i]) { if (i > 2) primes[nprimes++] = i; for (uint64_t j = (uint64_t)i * i; j <= R; j += i) is[j] = 1; } }
    free(is);
    // list of (q = p^k, lp)
    uint64_t nq = 0; for (int i = 0; i < nprimes; i++) { uint64_t q = primes[i]; while (q <= Y) { nq++; if (q > Y / primes[i]) break; q *= primes[i]; } }
    uint64_t *Q = (uint64_t *)malloc(8 * nq); uint16_t *LP = (uint16_t *)malloc(2 * nq); nq = 0;
    for (int i = 0; i < nprimes; i++) { uint64_t q = primes[i]; uint16_t lp = (uint16_t)lround(32.0 * log2((double)primes[i]));
        while (q <= Y) { Q[nq] = q; LP[nq] = lp; nq++; if (q > Y / primes[i]) break; q *= primes[i]; } }
    // odd numbers n = 2*i+3, i = 0 .. M-1, n <= Y
    uint64_t M = (Y - 3) / 2 + 1;
    uint64_t nseg = (M + SEG - 1) / SEG;
    int T = omp_get_max_threads();
    uint64_t *hist = (uint64_t *)calloc((size_t)T * MAXRUN, 8);
    uint64_t *first = (uint64_t *)calloc(T, 8), *last = (uint64_t *)calloc(T, 8), *np2 = (uint64_t *)calloc(T, 8);
    int *whole = (int *)calloc(T, sizeof(int));
    long long selftest_bad = 0;
    #pragma omp parallel num_threads(T)
    {
        int th = omp_get_thread_num();
        uint64_t s0 = nseg * th / T, s1 = nseg * (th + 1) / T;
        uint16_t *val = (uint16_t *)malloc(2 * SEG);
        uint64_t *next = (uint64_t *)malloc(8 * nq);   // next odd-index (global) hit by q
        uint64_t base = s0 * (uint64_t)SEG;            // global index of segment start
        for (uint64_t k = 0; k < nq; k++) { uint64_t q = Q[k]; uint64_t lo = 2 * base + 3; uint64_t m = ((lo + q - 1) / q) * q; if ((m & 1) == 0) m += q; next[k] = (m - 3) / 2; }
        uint64_t run = 0; int seenP2 = 0; uint64_t *h = hist + (size_t)th * MAXRUN; uint64_t cntp2 = 0;
        for (uint64_t s = s0; s < s1; s++) {
            uint64_t b = s * (uint64_t)SEG, e = b + SEG; if (e > M) e = M; uint32_t len = (uint32_t)(e - b);
            memset(val, 0, 2 * (size_t)len);
            for (uint64_t k = 0; k < nq; k++) { uint64_t j = next[k]; if (j >= e) continue; uint64_t q = Q[k]; uint16_t add = (uint16_t)((1u << 11) + LP[k]);
                uint64_t off = j - b; for (; off < len; off += q) val[off] += add; next[k] = b + off; }
            // for segments far from 0, log2(n) varies by < 0.6 (< 20 units) inside a segment, so a
            // per-segment constant is enough (total error <= 22 + 20 < 320 on either side).
            int exact = (b < (1ull << 23));
            int ln_seg = (int)(32.0 * log2((double)(2 * b + 3)));
            for (uint32_t i = 0; i < len; i++) {
                uint64_t n = 2 * (b + i) + 3; uint32_t v = val[i]; int c = v >> 11; int lg = v & 2047;
                int ln = exact ? (int)(32.0 * log2((double)n)) : ln_seg; int om = c + ((ln - lg) > 320);
                if (b + i < 1000000) {
                    if (om != omega_td(n)) {
                        #pragma omp atomic
                        selftest_bad++;
                    }
                }
                if (om <= 2) { cntp2++; if (!seenP2) { first[th] = run; seenP2 = 1; } else if (run) { h[run < MAXRUN ? run : MAXRUN - 1]++; } run = 0; }
                else run++;
            }
        }
        last[th] = run; whole[th] = !seenP2; np2[th] = cntp2;
        free(val); free(next);
    }
    // merge
    uint64_t H[MAXRUN]; memset(H, 0, sizeof H); uint64_t tot = 0;
    for (int t = 0; t < T; t++) { for (int r = 0; r < MAXRUN; r++) H[r] += hist[(size_t)t * MAXRUN + r]; tot += np2[t]; if (whole[t]) { fprintf(stderr, "chunk without P2: unsupported\n"); return 2; } }
    if (first[0]) H[first[0] < MAXRUN ? first[0] : MAXRUN - 1]++;
    for (int t = 0; t + 1 < T; t++) { uint64_t r = last[t] + first[t + 1]; if (r) H[r < MAXRUN ? r : MAXRUN - 1]++; }
    uint64_t final_run = last[T - 1];
    printf("# Y = %llu ; odd numbers in [3,Y]: %llu ; odd P2 (Omega<=2) count: %llu\n", (unsigned long long)Y, (unsigned long long)M, (unsigned long long)tot);
    printf("# selftest mismatches (first 1e6 odd numbers vs trial division): %lld\n", selftest_bad);
    printf("# final run touching Y (not in histogram): %llu\n", (unsigned long long)final_run);
    printf("# runlength  count\n");
    for (int r = 1; r < MAXRUN; r++) if (H[r]) printf("%d %llu\n", r, (unsigned long long)H[r]);
    return 0;
}
