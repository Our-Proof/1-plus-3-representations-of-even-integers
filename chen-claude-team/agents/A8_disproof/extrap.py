"""A8 task 5: growth of the exhaustive maxima (N <= 1e10) and model-based extrapolation into the gap.

For every half-decade bin of the exhaustive run: max g(N) (least Goldbach prime), max pmin(N), max w(N),
their ratios to ln^2 N, and for the w-record holder the model "cumulative hazard"
    Lambda_N(w) = sum_{m odd P2, m < w} S_m(N)/ln N,   S_m(N) = 2 * prod_{3<=l<=1000} (1-[l | N-m])/(1-1/l)
which under the independent model should be about ln(#N in the bin) for the bin maximum.
Then: predicted max of w over all even N <= X from  #oddP2(M*) * c / ln X = ln(X/2), c in {2C2, 2}.

Usage: python extrap.py [bins_file]   -> extrap_table.txt
"""
import math, sys
from bisect import bisect_right
from common import primes_upto, odd_p2_upto

C2 = 0.6601618158468695739278121
ln = math.log
SP = [p for p in primes_upto(1000) if p > 2]
ANC = odd_p2_upto(2000000)


def hazard2(N, w):
    """sum over anchors m<w with N-m coprime to all primes <= z of  P(N-m prime | coprime to primes <= z),
    with z = min(1000, sqrt(N)) and P = prod_{l<=z} l/(l-1) / ln N  (capped at 1)."""
    z = min(1000, math.isqrt(N))
    ps = [2] + [l for l in SP if l <= z]
    mert = 1.0
    for l in ps:
        mert *= l / (l - 1.0)
    rho = min(1.0, mert / ln(N))
    t = 0
    for m in ANC:
        if m >= w:
            break
        n = N - m
        if all(n % l for l in ps if l < n):
            t += 1
    return t, -t * ln(1 - rho) if rho < 1 else float("inf")


def Mstar(X, c, nN=None):
    target = ln(nN if nN else X / 2) * ln(X) / c
    k = int(target)
    return ANC[k] if k < len(ANC) else None


def main():
    fn = sys.argv[1] if len(sys.argv) > 1 else "exh1e10/exh_bins.txt"
    out = ["# bin_lo bin_hi count | max_g g/ln^2 | max_pmin pmin/ln^2 | max_w w/ln^2 rank(w) | argmax_w t U=hazard ln(count) | model M*(c=2C2) M*(c=2)   [ln taken at the argmax / bin top]"]
    for line in open(fn):
        if line.startswith("#"):
            continue
        a, b, c, d = [x.split() for x in line.split("|")]
        lo, hi, cnt = int(a[0]), int(a[1]), int(a[2])
        if cnt < 1000:
            continue
        mg, ag = int(b[0]), int(b[1])
        mp, apm = int(c[0]), int(c[1])
        mw, aw = int(d[0]), int(d[1])
        t, U = hazard2(aw, mw)
        rank = bisect_right(ANC, mw)
        out.append(f"{lo} {hi} {cnt} | {mg} {mg/ln(ag)**2:.3f} | {mp} {mp/ln(apm)**2:.3f} | {mw} {mw/ln(aw)**2:.3f} {rank} | {aw} {t} {U:.2f} {ln(cnt):.2f} | {Mstar(hi, 2*C2, cnt)} {Mstar(hi, 2.0, cnt)}")
    out.append("# ---- extrapolation: predicted max of w(N) over all even N <= X (independent model), M* with #oddP2(M*)*c/ln X = ln(X/2)")
    out.append("# X lnX | M*(c=2C2=1.32: N without small odd prime factors) M*/ln^2X | M*(c=2: average N) | compare: R_pred_min(X) ~ 2C2*X/ln^2X (number of representations)")
    for X in [1e10, 4e18, 1e19, 1e25, 1e30, 1e40, 1e50, 1e60, 1e80, 1e96, math.exp(222.0)]:
        m1, m2 = Mstar(X, 2 * C2), Mstar(X, 2.0)
        out.append(f"{X:.3e} {ln(X):.2f} | {m1} {m1/ln(X)**2:.3f} | {m2} | {2*C2*X/ln(X)**2:.3e}")
    # known binary Goldbach datum for comparison
    out.append("# reference: Oliveira e Silva et al.: max least Goldbach prime up to 4e18 is 9781 at N=3325581707333960528; 9781/ln^2 N = %.3f" % (9781 / ln(3325581707333960528) ** 2))
    open("extrap_table.txt", "w").write("\n".join(out) + "\n")
    print("\n".join(out))


if __name__ == "__main__":
    main()
