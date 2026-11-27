/* V1 red team: end-to-end numerical check of the main-term formula of A5's THEOREM.md (section 5) at moderate N.
 *
 * For an even N and a toy configuration (k, y, z1, blocks with a_i) it computes directly
 *      S = sum_{p <= N prime} X(N-p)                         (X as defined in section 4, by factoring n = N-p)
 * and compares it with the claimed main term
 *      M = Li(N) * prod_i V^+_{2a_i}(S_i) * [ 1 - sum_i e_{2a_i+1}(S_i)/V^+_{2a_i}(S_i) - (1/lam) sum_{q in Q} w(q) q/(q-1)^2 ]
 * (all prime powers q^j treated through the density 1/phi(q^j d); the terms with q^j d >= N are negligible).
 * If the expansion (5.1), the signs, the phi(q^j d) bookkeeping and the product formulas are right, then
 * (S - M)/sqrt(N) must be "small": it is a signed sum of  ~#moduli  prime-number-theorem errors, each O(sqrt(N) log N)
 * under GRH and in practice much smaller.  A wrong main-term coefficient would show up as S - M of order M.
 * It also prints  #{p : p !| N, N-p != 1, good(N-p)}  and checks  good-count >= S - omega(N) - 1   ((4.1)).
 *
 * build: gcc -O2 -o mainterm_check mainterm_check.c -lm
 * usage: mainterm_check Nmax  (runs a fixed list of N <= Nmax and configurations)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>

static uint8_t *sv;            /* sv[i] = 1 iff 2i+1 is composite (i>=1) */
static uint64_t NMAX;

static void build(uint64_t n) {
    uint64_t h = n / 2 + 1;
    sv = (uint8_t *)calloc(h, 1);
    sv[0] = 1;
    for (uint64_t i = 1; (2 * i + 1) * (2 * i + 1) <= n; i++)
        if (!sv[i]) for (uint64_t j = 2 * i * (i + 1); j < h; j += 2 * i + 1) sv[j] = 1;
}
static int isprime(uint64_t x) { if (x == 2) return 1; if (x < 2 || x % 2 == 0) return 0; return !sv[x / 2]; }

static double Li(double x) {           /* int_2^x dt/log t, Simpson in s = log t */
    double a = log(2.0), b = log(x); int n = 200000; double h = (b - a) / n, tot = exp(a) / a + exp(b) / b;
    for (int i = 1; i < n; i++) { double s = a + i * h; tot += ((i & 1) ? 4.0 : 2.0) * exp(s) / s; }
    return tot * h / 3.0;
}
static double binom(int m, int j) { if (j < 0 || j > m) return 0; double r = 1; for (int i = 0; i < j; i++) r = r * (m - i) / (i + 1); return r; }

#define MAXB 6
#define MAXP 400
typedef struct { int nb; double hi[MAXB], lo[MAXB]; int a[MAXB]; double y; int k; } cfg_t;

static void run(uint64_t N, const cfg_t *c) {
    double L = log((double)N), ly = log(c->y), lam = c->k + 1 - L / ly;
    if (lam <= 0) { printf("  (lam<=0, skipped)\n"); return; }
    double z1 = c->hi[0];
    /* S_i, Q */
    int S[MAXB][MAXP], ns[MAXB]; int Q[MAXP], nq = 0; double w[MAXP];
    for (int i = 0; i < c->nb; i++) { ns[i] = 0;
        for (int q = 3; q < c->hi[i]; q += 2) if (isprime(q) && q >= c->lo[i] && N % q != 0) S[i][ns[i]++] = q; }
    for (int q = 3; q < c->y; q += 2) if (isprime(q) && q >= z1 && N % q != 0) { Q[nq] = q; w[nq] = 1.0 - log((double)q) / ly; nq++; }
    /* exact main-term factors */
    double Vp = 1.0, lossB = 0.0;
    for (int i = 0; i < c->nb; i++) {
        int J = 2 * c->a[i] + 1; double e[64]; for (int j = 0; j <= J; j++) e[j] = 0; e[0] = 1;
        for (int t = 0; t < ns[i]; t++) { double g = 1.0 / (S[i][t] - 1); for (int j = J; j >= 1; j--) e[j] += e[j - 1] * g; }
        double vp = 0; for (int j = 0; j <= 2 * c->a[i]; j++) vp += ((j & 1) ? -1 : 1) * e[j];
        Vp *= vp; lossB += e[J] / vp;
    }
    double A1 = 0; for (int t = 0; t < nq; t++) A1 += w[t] * Q[t] / ((double)(Q[t] - 1) * (Q[t] - 1));
    double bracket = 1 - lossB - A1 / lam;
    double M = Li((double)N) * Vp * bracket;
    /* direct sum */
    double Ssum = 0; long long ngood = 0, nprimes = 0; int omegaN = 0;
    { uint64_t t = N; for (uint64_t q = 2; q * q <= t; q++) if (t % q == 0) { omegaN++; while (t % q == 0) t /= q; } if (t > 1) omegaN++; }
    for (uint64_t p = 2; p <= N; p = (p == 2 ? 3 : p + 2)) {
        if (!isprime(p)) continue;
        nprimes++;
        uint64_t n = N - p;                 /* n >= 1 because N is even, not prime */
        double ys[MAXB], xs[MAXB]; int anysmall = 0;
        for (int i = 0; i < c->nb; i++) { int m = 0;
            for (int t = 0; t < ns[i]; t++) if (n % S[i][t] == 0) m++;
            if (m == 0) { ys[i] = xs[i] = 1; }
            else { anysmall = 1; ys[i] = binom(m - 1, 2 * c->a[i]); xs[i] = -binom(m - 1, 2 * c->a[i] + 1); } }
        double sw = 0;
        for (int t = 0; t < nq; t++) { uint64_t r = n; while (r % Q[t] == 0) { r /= Q[t]; sw += w[t]; } }
        double xtop = 1 - sw / lam, prod = 1;
        for (int i = 0; i < c->nb; i++) prod *= ys[i];
        double X = xtop * prod;
        for (int i = 0; i < c->nb; i++) { double pr = 1; for (int j = 0; j < c->nb; j++) if (j != i) pr *= ys[j]; X -= (ys[i] - xs[i]) * pr; }
        int good = (!anysmall) && xtop > 0;
        if (X > (good ? 1.0 : 0.0) + 1e-9) printf("  POINTWISE VIOLATION at p=%llu\n", (unsigned long long)p);
        Ssum += X;
        if (good && N % p != 0 && n != 1) ngood++;
    }
    /* crude size of the theorem's GRH remainder bound, G = {(q,1)} plus all higher powers also through GRH (upper estimate) */
    double c0 = L / (8 * M_PI) + 1 / (4 * M_PI) + 6 / L, c1 = 1 / (2 * M_PI) + 3 / L;
    double T0 = 1, nD = 0; double cnt[MAXB], odd[MAXB];
    for (int i = 0; i < c->nb; i++) { cnt[i] = 0; for (int j = 0; j <= 2 * c->a[i]; j++) cnt[i] += binom(ns[i], j); odd[i] = binom(ns[i], 2 * c->a[i] + 1); T0 *= cnt[i]; }
    nD = T0; for (int i = 0; i < c->nb; i++) nD += T0 * odd[i] / cnt[i];
    double C1 = 0; for (int t = 0; t < nq; t++) C1 += w[t];
    double remb = sqrt((double)N) * (c0 + c1 * L) * (nD + 2 * C1 * T0 / lam);      /* ell(m) <= L, powers j>=2: factor 2 */
    printf("  N=%llu (omega=%d) k=%d y=%.1f z1=%.1f lam=%.4f |Q|=%d  V+=%.6f bracket=%.5f\n"
           "     S=sum X = %.3f   M=main = %.3f   (S-M)/M = %+.5f   (S-M)/sqrt(N) = %+.3f   [GRH bound/sqrt(N) ~ %.0f, #D=%.0f]\n"
           "     good primes = %lld  (>= S - omega - 1 = %.3f : %s)   pi(N) = %lld\n",
           (unsigned long long)N, omegaN, c->k, c->y, z1, lam, nq, Vp, bracket, Ssum, M, (Ssum - M) / M, (Ssum - M) / sqrt((double)N),
           remb / sqrt((double)N), nD, ngood, Ssum - omegaN - 1, (ngood >= Ssum - omegaN - 1 - 1e-6) ? "ok" : "VIOLATION", nprimes);
}

int main(int argc, char **argv) {
    NMAX = (argc > 1) ? strtoull(argv[1], 0, 10) : 100000000ULL;
    build(NMAX + 10);
    uint64_t Ns[] = { 1ULL << 20, 1ULL << 23, 1ULL << 26, 1ULL << 29, 1ULL << 30,
                      2ULL * 3 * 5 * 7 * 11 * 13 * 17 * 19, 2ULL * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23, 100000000ULL, 100000002ULL, 100000004ULL,
                      2ULL * 11 * 13 * 17 * 19 * 23 * 29, 2ULL * 31 * 37 * 41 * 43 * 47, 1000000000ULL, 1000000006ULL, 999999998ULL };
    for (unsigned t = 0; t < sizeof(Ns) / sizeof(Ns[0]); t++) {
        uint64_t N = Ns[t]; if (N > NMAX) continue;
        double Ld = log((double)N);
        printf("N = %llu\n", (unsigned long long)N);
        /* config A: like cell 0 of the certificate: {3,5,7} complete (a=4), [11,z1) with a=0, weights on [z1,y), k=4 */
        cfg_t A; A.nb = 2; A.k = 4; A.y = exp(Ld / 3.7); A.hi[0] = 24.0; A.lo[0] = 10.0; A.a[0] = 0; A.hi[1] = 10.0; A.lo[1] = 3.0; A.a[1] = 4;
        if (A.y > A.hi[0] + 1) run(N, &A);
        /* config B: genuinely truncated Bonferroni blocks: [11,30) a=1, {3,5,7} a=1, k=4 */
        cfg_t B; B.nb = 2; B.k = 4; B.y = exp(Ld / 3.6); B.hi[0] = 30.0; B.lo[0] = 10.0; B.a[0] = 1; B.hi[1] = 10.0; B.lo[1] = 3.0; B.a[1] = 1;
        if (B.y > B.hi[0] + 1) run(N, &B);
        /* config C: three blocks, k=3 (shows the formula for another k; bracket may be negative, the identity is still tested) */
        cfg_t C; C.nb = 3; C.k = 3; C.y = exp(Ld / 3.2); C.hi[0] = 48.0; C.lo[0] = 18.0; C.a[0] = 1; C.hi[1] = 18.0; C.lo[1] = 6.0; C.a[1] = 1;
        C.hi[2] = 6.0; C.lo[2] = 3.0; C.a[2] = 2;
        if (C.y > C.hi[0] + 1) run(N, &C);
        /* config D: k=5, a=0 top block, like the k=5 certificate */
        cfg_t D; D.nb = 2; D.k = 5; D.y = exp(Ld / 4.4); D.hi[0] = 16.5; D.lo[0] = 6.4; D.a[0] = 0; D.hi[1] = 6.4; D.lo[1] = 3.0; D.a[1] = 4;
        if (D.y > D.hi[0] + 1) run(N, &D);
        fflush(stdout);
    }
    return 0;
}
