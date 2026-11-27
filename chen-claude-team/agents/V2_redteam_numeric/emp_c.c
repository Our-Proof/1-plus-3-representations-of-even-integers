/* V2 empirical test (c): Lemma A of THEOREM.md on real data.
   For x in {1e5,1e6,1e7,1e8}, odd moduli m (all odd m <= 1199 plus larger prime powers / composites)
   and ALL reduced residue classes a:  |pi(x;m,a) - Li(x)/phi(m)| <= E(x,m) = sqrt(x) [c1(log x) ell(m) + c0(log x)] ?
   build: gcc -O2 -fopenmp emp_c.c -o emp_c.exe -lm     run: ./emp_c.exe > emp_c.log   */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <omp.h>

static double Li(double x) {
    double lx = log(x), s = 0, t = 1;
    for (int k = 1; k < 500; k++) { t *= lx / k; s += t / k; if (t / k < 1e-18 * s) break; }
    return 0.5772156649015329 + log(lx) + s - 1.0451637801174928;
}
static uint32_t gcd32(uint32_t a, uint32_t b) { while (b) { uint32_t t = a % b; a = b; b = t; } return a; }

typedef struct { double maxdev, ratio; uint32_t arg; long long nclass; int viol; } res_t;

int main(void) {
    const uint32_t X = 100000000u;
    double t0 = omp_get_wtime();
    uint8_t *sv = (uint8_t *)malloc(X / 2 + 1);          /* sv[i] <-> 2i+1 */
    memset(sv, 1, X / 2 + 1); sv[0] = 0;
    for (uint32_t i = 1; (2 * i + 1) * (uint64_t)(2 * i + 1) <= X; i++)
        if (sv[i]) for (uint64_t j = (uint64_t)(2 * i + 1) * (2 * i + 1) / 2; j <= X / 2; j += 2 * i + 1) sv[j] = 0;
    uint32_t *pr = (uint32_t *)malloc(sizeof(uint32_t) * 5800000);
    size_t np = 0; pr[np++] = 2;
    for (uint32_t i = 1; 2 * i + 1 <= X; i++) if (sv[i]) pr[np++] = 2 * i + 1;
    free(sv);
    const double xs[4] = {1e5, 1e6, 1e7, 1e8};
    size_t cut[4];
    for (int c = 0; c < 4; c++) { size_t i = 0; while (i < np && pr[i] <= xs[c]) i++; cut[c] = i; }
    printf("primes <= 1e8: %zu ; pi(1e5..1e8) = %zu %zu %zu %zu  (expected 9592 78498 664579 5761455)\n", np, cut[0], cut[1], cut[2], cut[3]);
    /* moduli */
    static uint32_t mods[2000]; int nm = 0;
    for (uint32_t m = 1; m <= 1199; m += 2) mods[nm++] = m;
    const uint32_t extra[] = {2187, 3125, 6561, 14641, 15015, 15625, 16807, 19683, 50625, 59049, 65537, 99991, 100003,
                              255255, 531441, 1000003, 1953125, 4782969, 9765625, 10000019};
    for (size_t i = 0; i < sizeof(extra) / sizeof(extra[0]); i++) mods[nm++] = extra[i];
    res_t (*res)[4] = calloc(nm, sizeof(res_t[4]));
    double *ells = calloc(nm, sizeof(double)); uint32_t *phis = calloc(nm, 4); int *types = calloc(nm, sizeof(int));
    #pragma omp parallel for schedule(dynamic, 1) num_threads(6)
    for (int mi = 0; mi < nm; mi++) {
        uint32_t m = mods[mi];
        /* factor m */
        uint32_t t = m, phi = m; double ell = log((double)m); int nf = 0, sqf = 1;
        for (uint32_t q = 3; (uint64_t)q * q <= t; q += 2) if (t % q == 0) {
            int e = 0; while (t % q == 0) { t /= q; e++; }
            phi = phi / q * (q - 1); ell -= log((double)q) / (q - 1); nf++; if (e > 1) sqf = 0;
        }
        if (t > 1) { phi = phi / t * (t - 1); ell -= log((double)t) / (t - 1); nf++; }
        ells[mi] = ell; phis[mi] = phi; types[mi] = (m == 1) ? 0 : (nf == 1 && sqf ? 1 : (sqf ? 2 : 3));
        uint32_t *cnt = (uint32_t *)calloc(m, sizeof(uint32_t));
        size_t i = 0;
        for (int c = 0; c < 4; c++) {
            for (; i < cut[c]; i++) cnt[pr[i] % m]++;
            double lx = log(xs[c]);
            double c0 = lx / (8 * M_PI) + 1 / (4 * M_PI) + 6 / lx, c1 = 1 / (2 * M_PI) + 3 / lx;
            double E = sqrt(xs[c]) * (c1 * ell + c0), li = Li(xs[c]) / phi;
            res_t r = {0, 0, 0, 0, 0};
            for (uint32_t a = 0; a < m; a++) {
                if (m > 1 && (a == 0 || gcd32(a, m) != 1)) continue;
                double dev = fabs((double)cnt[a] - li);
                r.nclass++;
                if (dev > r.maxdev) { r.maxdev = dev; r.arg = a; }
                if (dev > E) r.viol++;
            }
            r.ratio = r.maxdev / E;
            res[mi][c] = r;
        }
        free(cnt);
    }
    const char *tn[4] = {"m=1", "prime", "sqfree-composite", "non-sqfree"};
    for (int c = 0; c < 4; c++) {
        double lx = log(xs[c]);
        printf("\nx = %.0e   Li(x) = %.3f  sqrt(x) = %.1f  c0 = %.4f  c1 = %.4f\n", xs[c], Li(xs[c]), sqrt(xs[c]), lx / (8 * M_PI) + 1 / (4 * M_PI) + 6 / lx, 1 / (2 * M_PI) + 3 / lx);
        long long ncl = 0; int viol = 0;
        for (int ty = 0; ty < 4; ty++) {
            double best = -1, bestdev = -1; int bi = -1, bdi = -1; int cntm = 0;
            for (int mi = 0; mi < nm; mi++) if (types[mi] == ty) {
                cntm++; ncl += res[mi][c].nclass; viol += res[mi][c].viol;
                if (res[mi][c].ratio > best) { best = res[mi][c].ratio; bi = mi; }
                double nd = res[mi][c].maxdev / sqrt(xs[c]);
                if (nd > bestdev) { bestdev = nd; bdi = mi; }
            }
            printf("  %-17s %4d moduli: max |pi-Li/phi|/E = %.5f at m=%u a=%u (dev %.2f, E %.1f) ; max dev/sqrt(x) = %.4f at m=%u\n",
                   tn[ty], cntm, best, mods[bi], res[bi][c].arg, res[bi][c].maxdev, res[bi][c].maxdev / best, bestdev, mods[bdi]);
        }
        printf("  classes tested: %lld ; violations of Lemma A: %d\n", ncl, viol);
    }
    printf("\nselected moduli (max over a of |pi(x;m,a)-Li(x)/phi(m)| / E(x,m)) at x=1e5,1e6,1e7,1e8:\n");
    const uint32_t sel[] = {1, 3, 9, 15, 27, 45, 105, 225, 1155, 1125, 3125, 6561, 15015, 65537, 1000003, 9765625, 10000019};
    for (size_t s = 0; s < sizeof(sel) / sizeof(sel[0]); s++)
        for (int mi = 0; mi < nm; mi++) if (mods[mi] == sel[s])
            printf("  m=%-9u phi=%-8u ell=%7.4f  ratios: %.5f %.5f %.5f %.5f   devs: %.2f %.2f %.2f %.2f\n", mods[mi], phis[mi], ells[mi],
                   res[mi][0].ratio, res[mi][1].ratio, res[mi][2].ratio, res[mi][3].ratio,
                   res[mi][0].maxdev, res[mi][1].maxdev, res[mi][2].maxdev, res[mi][3].maxdev);
    printf("\ntime %.1fs\n", omp_get_wtime() - t0);
    return 0;
}
