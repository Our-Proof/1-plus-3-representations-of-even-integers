/* V2 empirical test (e): sampling sanity check at the true low end of the gap, N ~ 4e18..6e18,
   with the REAL parameters of cell 0 of cells_k4.json:
      k=4, La=42.8328, Lb=43.261128, log y=11.41035739832106, Q2=1205,
      blocks: [3.17094158781201, 2.365, a=0], [2.365, log 3, a=4]
   For each even N: M random primes p < N (uniform over primes; rejection sampling + deterministic
   Miller-Rabin), n = N - p, X(n) computed pointwise from the definition (THEOREM.md section 4),
   full Omega(n) by trial division to y, then MR / Pollard rho on the cofactor.
   Not a proof -- a plausibility check of the main-term density Vlb*(1-eta) = 0.0706.
   build: gcc -O2 -fopenmp emp_e.c -o emp_e.exe -lm     run: ./emp_e.exe [M] > emp_e.log */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <omp.h>
typedef unsigned __int128 u128;
typedef uint64_t u64;

static inline u64 mulmod(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }
static u64 powmod(u64 a, u64 e, u64 m) { u64 r = 1; a %= m; while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; } return r; }
static int isprime(u64 n) {
    if (n < 2) return 0;
    static const u64 sp[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (int i = 0; i < 12; i++) { if (n == sp[i]) return 1; if (n % sp[i] == 0) return 0; }
    u64 d = n - 1; int s = 0; while (!(d & 1)) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {       /* bases 2..37: deterministic for n < 3.3e24 */
        u64 x = powmod(sp[i], d, n);
        if (x == 1 || x == n - 1) continue;
        int comp = 1;
        for (int r = 1; r < s; r++) { x = mulmod(x, x, n); if (x == n - 1) { comp = 0; break; } }
        if (comp) return 0;
    }
    return 1;
}
static u64 gcd64(u64 a, u64 b) { while (b) { u64 t = a % b; a = b; b = t; } return a; }
static u64 rho(u64 n, u64 c) {
    u64 x = 2, y = 2, d = 1;
    while (d == 1) { x = (mulmod(x, x, n) + c) % n; y = (mulmod(y, y, n) + c) % n; y = (mulmod(y, y, n) + c) % n; d = gcd64(x > y ? x - y : y - x, n); }
    return d;
}
static u64 isqrt64(u64 n) { u64 r = (u64)sqrtl((long double)n); while ((u128)r * r > n) r--; while ((u128)(r + 1) * (r + 1) <= n) r++; return r; }
static u64 icbrt64(u64 n) { u64 r = (u64)cbrtl((long double)n); while ((u128)r * r * r > n) r--; while ((u128)(r + 1) * (r + 1) * (r + 1) <= n) r++; return r; }
/* Omega of c, all of whose prime factors are >= y (y^4 > c) */
static int omega_cof(u64 c, double y) {
    if (c == 1) return 0;
    if (isprime(c)) return 1;
    if ((double)c < y * y * y) return 2;
    u64 s = isqrt64(c); if (s * s == c) return 2 * (isprime(s) ? 1 : 2);
    u64 t = icbrt64(c); if (t * t * t == c) return 3;
    u64 f = c;
    for (u64 cc = 1; f == c; cc++) f = rho(c, cc);
    return (isprime(f) ? 1 : 2) + (isprime(c / f) ? 1 : 2);
}
static inline u64 splitmix(u64 *s) { u64 z = (*s += 0x9E3779B97F4A7C15ULL); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }
static long long altsum(int m, int J) {      /* sum_{j<=J} (-1)^j C(m,j) */
    long long s = 0, c = 1;
    for (int j = 0; j <= J; j++) { s += (j & 1) ? -c : c; if (j + 1 > m) break; c = c * (m - j) / (j + 1); }
    return s;
}

int main(int argc, char **argv) {
    int M = argc > 1 ? atoi(argv[1]) : 100000;
    const int K = 4;
    const double Lb = 43.261128, La = 42.8328, ly = 11.41035739832106, lz = 3.17094158781201, lmid = 2.365;
    const double y = exp(ly), z1 = exp(lz), bmid = exp(lmid), lam = K + 1 - Lb / ly;
    const int a2 = 0, a3 = 4;
    /* primes < y */
    int lim = (int)y + 2; char *sv = calloc(lim + 1, 1); int *pr = malloc(sizeof(int) * 10000); int np = 0;
    for (int i = 2; i <= lim; i++) if (!sv[i]) { if (i < y) pr[np++] = i; for (long long j = (long long)i * i; j <= lim; j += i) sv[j] = 1; }
    double *w = malloc(sizeof(double) * np);
    int i3lo = -1, i2lo = -1, iq = -1;      /* block3 = odd primes [3, bmid), block2 = [bmid, z1), Q0 = [z1, y) */
    for (int i = 0; i < np; i++) { w[i] = 1.0 - log((double)pr[i]) / ly; if (i3lo < 0 && pr[i] >= 3) i3lo = i; if (i2lo < 0 && pr[i] >= bmid) i2lo = i; if (iq < 0 && pr[i] >= z1) iq = i; }
    printf("cell 0 parameters: k=%d La=%.4f Lb=%.6f  y=%.3f  z1=%.4f  b3=%.4f  lambda=%.6f  primes<y: %d\n", K, La, Lb, y, z1, bmid, lam, np);
    printf("block3 (a=%d): ", a3); for (int i = i3lo; i < i2lo; i++) printf("%d ", pr[i]); printf(" block2 (a=%d): ", a2); for (int i = i2lo; i < iq; i++) printf("%d ", pr[i]);
    printf(" weighted block: %d primes in [%d, %d]\n", np - iq, pr[iq], pr[np - 1]);
    /* uniform (N-independent) density of the certificate: Vlb (1 - eta) */
    double A1 = 0; for (int i = iq; i < np; i++) { double q = pr[i]; A1 += w[i] * q / ((q - 1) * (q - 1)); }
    double e1B2 = 0; for (int i = i2lo; i < iq; i++) e1B2 += 1.0 / (pr[i] - 1);
    double VB3 = 1; for (int i = i3lo; i < i2lo; i++) VB3 *= 1.0 - 1.0 / (pr[i] - 1);
    double eta = A1 / lam + e1B2;
    printf("uniform: A1=%.9f  A1/lam=%.9f  e1(B2)=%.9f  eta=%.9f  1-eta=%.9f  Vlb=V(B3)=%.6f  Vlb*(1-eta)=%.6f\n", A1, A1 / lam, e1B2, eta, 1 - eta, VB3, VB3 * (1 - eta));
    const u64 Ns[] = {4000000000000000002ULL, 4000000002231369730ULL, 4611686018427387904ULL, 4919118260707931280ULL, 6000000000000000000ULL, 5999999999999999998ULL};
    const char *Nn[] = {"4e18+2", "4e18+2231369730", "2^62", "8*47#", "6e18", "6e18-2"};
    for (int t = 0; t < 6; t++) {
        u64 N = Ns[t];
        double L = log((double)N);
        if (!(L >= La && L <= Lb)) { printf("N outside cell!\n"); continue; }
        /* N-dependent true main density */
        double Vp = 1, e1S2 = 0, topS = 0; int nS3 = 0, nS2 = 0, nQ = 0;
        for (int i = i3lo; i < i2lo; i++) if (N % pr[i]) { Vp *= 1.0 - 1.0 / (pr[i] - 1); nS3++; }
        for (int i = i2lo; i < iq; i++) if (N % pr[i]) { e1S2 += 1.0 / (pr[i] - 1); nS2++; }
        for (int i = iq; i < np; i++) if (N % pr[i]) { double q = pr[i]; topS += w[i] * q / ((q - 1) * (q - 1)); nQ++; }
        double Dtrue = Vp * (1 - e1S2 - topS / lam);
        /* sample primes */
        u64 *ps = malloc(sizeof(u64) * M); u64 seed = 0x1234567ULL + 1000003ULL * t; int got = 0; long long tries = 0;
        while (got < M) { u64 r = splitmix(&seed) % N; tries++; if (r < 3 || !(r & 1)) continue; if (isprime(r)) ps[got++] = r; }
        double sX = 0, sX2 = 0; long long ngood = 0, nle[8] = {0}, hist[70] = {0}, nviol1 = 0, nviol2 = 0, npos = 0; double minX = 1e9;
        #pragma omp parallel for schedule(dynamic, 256) num_threads(6) reduction(+:sX,sX2,ngood,nviol1,nviol2,npos) reduction(+:nle[:8],hist[:70]) reduction(min:minX)
        for (int s = 0; s < M; s++) {
            u64 p = ps[s], n = N - p, c = n;
            int Om = 0, m3 = 0, m2 = 0; double tw = 0;
            for (int i = 0; i < np; i++) {
                u64 q = pr[i];
                if (c % q) continue;
                int v = 0; while (c % q == 0) { c /= q; v++; }
                Om += v;
                if (N % q == 0) continue;                 /* q | N: not in any S_i or Q */
                if (i >= i3lo && i < i2lo) m3++;
                else if (i >= i2lo && i < iq) m2++;
                else if (i >= iq) tw += v * w[i];
            }
            Om += omega_cof(c, y);
            long long y3 = altsum(m3, 2 * a3), x3 = altsum(m3, 2 * a3 + 1), y2 = altsum(m2, 2 * a2), x2 = altsum(m2, 2 * a2 + 1);
            double xtop = 1.0 - tw / lam;
            double X = xtop * y2 * y3 - (double)(y2 - x2) * y3 - (double)(y3 - x3) * y2;
            int good = (m3 == 0 && m2 == 0 && xtop > 0);
            if (X > (good ? 1.0 : 0.0) + 1e-12) nviol1++;
            if (good && (N % p) && n != 1 && !(n >= 2 && Om <= K)) nviol2++;
            sX += X; sX2 += X * X; ngood += good; if (X > 0) npos++;
            if (X < minX) minX = X;
            for (int j = 1; j <= 7; j++) if (Om <= j && n >= 2) nle[j]++;
            hist[Om < 69 ? Om : 69]++;
        }
        double mean = sX / M, sd = sqrt(sX2 / M - mean * mean), se = sd / sqrt((double)M);
        printf("\nN = %llu (%s), log N = %.6f; q|N among sieve primes: S3 has %d of 3, S2 has %d of 5, Q has %d of %d\n", (unsigned long long)N, Nn[t], L, nS3, nS2, nQ, np - iq);
        printf("  sampled primes: %d (%.2f random draws per prime; expected ~%.2f)\n", M, (double)tries / M, L);
        printf("  mean X(N-p) = %.5f +- %.5f (1 s.e.; sd %.3f, min X %.2f)   true main density for this N = %.5f   certificate lower bound Vlb(1-eta) = %.5f   [mean - Dtrue = %+.2f s.e.]\n",
               mean, se, sd, minX, Dtrue, VB3 * (1 - eta), (mean - Dtrue) / se);
        printf("  fraction good(N-p) = %.5f ; fraction X>0 = %.5f ; Prop.1 violations %lld ; Prop.2 violations %lld\n", (double)ngood / M, (double)npos / M, nviol1, nviol2);
        printf("  fraction with Omega(N-p) <= 1,2,3,4,5 : %.5f %.5f %.5f %.5f %.5f\n", (double)nle[1] / M, (double)nle[2] / M, (double)nle[3] / M, (double)nle[4] / M, (double)nle[5] / M);
        printf("  Omega histogram (1..12): "); for (int j = 1; j <= 12; j++) printf("%lld ", hist[j]); printf("\n");
        free(ps);
    }
    return 0;
}
