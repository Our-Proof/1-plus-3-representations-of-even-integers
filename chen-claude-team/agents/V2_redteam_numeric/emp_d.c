/* V2 empirical test (d): the Rosser-Schoenfeld bounds (E2 of THEOREM.md) on 286 <= x <= 1e9.
   (RS-a) sum_{p<=x} 1/p > loglog x + B - 1/(2 log^2 x)  (x>1);   < loglog x + B + 1/(2 log^2 x)  (x >= 286)
   (RS-b) pi(x) < (x/log x)(1 + 3/(2 log x))  (x > 1)
   Worst cases: upper bounds at x = p (just after the jump), lower bound at x -> p^- (just before).
   build: gcc -O2 emp_d.c -o emp_d.exe -lm     run: ./emp_d.exe > emp_d.log */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>

int main(void) {
    const uint64_t X = 1000000000ULL;
    const long double B = 0.2614972128476427837554268386086958590516L;
    clock_t t0 = clock();
    uint32_t sq = 31623;
    uint8_t *small = calloc(sq + 1, 1);
    uint32_t *bp = malloc(sizeof(uint32_t) * 4000); int nb = 0;
    for (uint32_t i = 2; i <= sq; i++) if (!small[i]) { bp[nb++] = i; for (uint32_t j = i * i; j <= sq; j += i) small[j] = 1; }
    const uint32_t SEG = 1u << 20;                 /* numbers per segment */
    uint8_t *seg = malloc(SEG);
    long double S = 0.0L, Sprev = 0.0L;
    uint64_t pi = 0;
    /* statistics */
    long double max_up = -1e9L, max_lo = -1e9L, max_pi = -1e9L;     /* normalized: (S - loglog - B)*2log^2 ; etc. for x >= 286 */
    uint64_t arg_up = 0, arg_lo = 0, arg_pi = 0;
    uint64_t last_up_fail = 0, last_lo_fail = 0, last_pi_fail = 0, nfail_up286 = 0, nfail_lo = 0, nfail_pi = 0;
    long double min_slack_up_abs = 1e9L, min_slack_lo_abs = 1e9L;
    /* checkpoints for a table */
    const uint64_t cps[] = {286, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000};
    int ncp = 8, icp = 0;
    for (uint64_t lo = 0; lo <= X; lo += SEG) {
        uint64_t hi = lo + SEG - 1; if (hi > X) hi = X;
        memset(seg, 1, SEG);
        for (int i = 0; i < nb; i++) {
            uint64_t p = bp[i]; if (p * p > hi) break;
            uint64_t st = (lo + p - 1) / p * p; if (st < p * p) st = p * p;
            for (uint64_t j = st; j <= hi; j += p) seg[j - lo] = 0;
        }
        for (uint64_t n = (lo < 2 ? 2 : lo); n <= hi; n++) {
            while (icp < ncp && cps[icp] < n) {      /* x = cps[icp] lies before prime/number n: S, pi are the values at x */
                long double x = (long double)cps[icp], lx = logl(x);
                printf("  x=%-11llu pi(x)=%-9llu sum1/p=%.15Lf  (S-loglog x-B)*2log^2x = %+.6Lf   pi(x)/[(x/log x)(1+1.5/log x)] = %.6Lf\n",
                       (unsigned long long)cps[icp], (unsigned long long)pi, S, (S - logl(lx) - B) * 2 * lx * lx, (long double)pi / (x / lx * (1 + 1.5L / lx)));
                icp++;
            }
            if (!seg[n - lo]) continue;
            long double p = (long double)n, lp = logl(p), llp = logl(lp), h = 0.5L / (lp * lp);
            /* lower bound at x -> p^- : S(p^-) >= loglog p + B - h */
            long double dlo = (llp + B - S) / h;          /* must be <= 1 */
            if (n >= 3) {
                if (dlo > 1.0L) { nfail_lo++; last_lo_fail = n; }
                if (n >= 286 && dlo > max_lo) { max_lo = dlo; arg_lo = n; }
                if (n >= 286 && (S - (llp + B - h)) < min_slack_lo_abs) min_slack_lo_abs = S - (llp + B - h);
            }
            S += 1.0L / p; pi++;
            /* upper bound at x = p : S(p) < loglog p + B + h */
            long double dup = (S - llp - B) / h;          /* must be < 1 */
            if (dup >= 1.0L) { last_up_fail = n; if (n >= 286) nfail_up286++; }
            if (n >= 286 && dup > max_up) { max_up = dup; arg_up = n; }
            if (n >= 286 && (llp + B + h - S) < min_slack_up_abs) min_slack_up_abs = llp + B + h - S;
            /* pi bound at x = p */
            long double rp = (long double)pi / (p / lp * (1.0L + 1.5L / lp));
            if (rp >= 1.0L) { nfail_pi++; last_pi_fail = n; }
            if (n >= 286 && rp > max_pi) { max_pi = rp; arg_pi = n; }
        }
    }
    while (icp < ncp) {
        long double x = (long double)cps[icp], lx = logl(x);
        printf("  x=%-11llu pi(x)=%-9llu sum1/p=%.15Lf  (S-loglog x-B)*2log^2x = %+.6Lf   pi(x)/[(x/log x)(1+1.5/log x)] = %.6Lf\n",
               (unsigned long long)cps[icp], (unsigned long long)pi, S, (S - logl(lx) - B) * 2 * lx * lx, (long double)pi / (x / lx * (1 + 1.5L / lx)));
        icp++;
    }
    printf("primes <= 1e9: %llu (expected 50847534)\n", (unsigned long long)pi);
    printf("(RS-a) upper, x in [286,1e9] at every prime: max (S(p)-loglog p-B)/(1/(2log^2 p)) = %.6Lf at p=%llu ; min absolute slack = %.3Le ; violations with p>=286: %llu ; largest prime where the upper bound FAILS: %llu\n",
           max_up, (unsigned long long)arg_up, min_slack_up_abs, (unsigned long long)nfail_up286, (unsigned long long)last_up_fail);
    printf("(RS-a) lower, x->p^- for every prime 286<=p<=1e9: max (loglog p+B-S(p^-))/(1/(2log^2 p)) = %.6Lf at p=%llu ; min absolute slack = %.3Le ; violations (all p>=3): %llu (last at %llu)\n",
           max_lo, (unsigned long long)arg_lo, min_slack_lo_abs, (unsigned long long)nfail_lo, (unsigned long long)last_lo_fail);
    printf("(RS-b) pi(p) / [(p/log p)(1+1.5/log p)] : max over primes 286<=p<=1e9 = %.6Lf at p=%llu ; violations (all primes): %llu (last at %llu)\n",
           max_pi, (unsigned long long)arg_pi, (unsigned long long)nfail_pi, (unsigned long long)last_pi_fail);
    printf("time %.1fs\n", (double)(clock() - t0) / CLOCKS_PER_SEC);
    return 0;
}
