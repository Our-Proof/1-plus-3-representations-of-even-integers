"""A8 task 3: Hardy-Littlewood type prediction for R(N) = #{p prime : N-p in P2, N-p>=2}.

  R1(N) = #{p : N-p prime}       ~ S(N) * I_1(N),   I_1 = int_2^{N-2} dt / (ln t ln(N-t))
  R2(N) = #{p : Omega(N-p) = 2}  ~ S(N) * sum_{3<=q<=sqrt N, q prime, q !| N} (q-1)/(q-2) * I_q(N),
          I_q = int_q^{(N-2)/q} dt / (ln t ln(N-q t))      (m = q*t, q <= t both prime)
  S(N)  = 2 C_2 prod_{l | N, l > 2} (l-1)/(l-2),  C_2 = twin prime constant.
(For q | N, or q = 2, the progression N - q*t has a fixed prime divisor: at most one representation each.)

Usage: python heur.py [counts_file ...]     -> heur_check.txt, heur_gap.txt
"""
import math, sys
from common import primes_upto

C2 = 0.6601618158468695739278121
GX = (0.1834346424956498, 0.5255324099163290, 0.7966664774136267, 0.9602898564975363)
GW = (0.3626837833783620, 0.3137066458778873, 0.2223810344533745, 0.1012285362903763)
ln = math.log


def gl(f, a, b):
    c, h = 0.5 * (a + b), 0.5 * (b - a)
    s = 0.0
    for x, w in zip(GX, GW):
        s += w * (f(c - h * x) + f(c + h * x))
    return s * h


def dyadic(lo, hi, start):
    """break points lo=start-based dyadic grid within [lo,hi]"""
    pts = [lo]
    x = max(lo, start)
    while True:
        x *= 2
        if x >= hi:
            break
        pts.append(x)
    pts.append(hi)
    return pts


def I_q(N, q):
    """(1/q) * int_{u=2}^{N-q^2} du / (ln((N-u)/q) ln u)   [u = N - q t]"""
    top = N - q * q
    if top <= 2:
        return 0.0
    lq = ln(q)
    f = lambda u: 1.0 / ((ln(N - u) - lq) * ln(u))
    mid = min(N / 2.0, top)
    s = 0.0
    pts = dyadic(2.0, mid, 2.0)
    for a, b in zip(pts, pts[1:]):
        s += gl(f, a, b)
    if top > mid:
        # v = N-u from q^2 to N/2
        g = lambda v: 1.0 / ((ln(v) - lq) * ln(N - v))
        pts = dyadic(float(q * q), N / 2.0, float(q * q))
        for a, b in zip(pts, pts[1:]):
            s += gl(g, a, b)
    return s / q


def S(N, P):
    s = 2 * C2
    n = N
    for l in P:
        if l * l > n:
            break
        if n % l == 0:
            if l > 2:
                s *= (l - 1) / (l - 2)
            while n % l == 0:
                n //= l
    if n > 2:
        s *= (n - 1) / (n - 2)
    return s


def predict(N, P, qmax=None, Sval=None):
    s = S(N, P) if Sval is None else Sval
    pts = dyadic(2.0, N / 2.0, 2.0)  # I_1 = 2 * int_2^{N/2} du / (ln u ln(N-u))
    f1 = lambda u: 1.0 / (ln(N - u) * ln(u))
    r1 = s * 2.0 * sum(gl(f1, a, b) for a, b in zip(pts, pts[1:]))
    r2 = 0.0
    lim = int(math.sqrt(N)) if qmax is None else min(qmax, int(math.sqrt(N)))
    for q in P:
        if q < 3:
            continue
        if q > lim:
            break
        if Sval is None and N % q == 0:
            continue
        r2 += (q - 1) / (q - 2) * I_q(N, q)
    return s, r1, s * r2


def main():
    files = sys.argv[1:] or ["exh1e9/exh_counts.txt", "exh1e10/exh_counts.txt"]
    P = primes_upto(110000)
    out = ["# N  S(N)  R1_exact R1_pred ratio | R2_exact R2_pred ratio | R_exact R_pred ratio | (R_exact-R_pred)/sqrt(R_pred)"]
    seen = set()
    for fn in files:
        try:
            rows = [l.split() for l in open(fn) if l.strip() and not l.startswith("#")]
        except OSError:
            continue
        for a, b, c in rows:
            N, R1, R2 = int(a), int(b), int(c)
            if N in seen:
                continue
            seen.add(N)
            s, p1, p2 = predict(N, P)
            out.append(f"{N} {s:.5f} {R1} {p1:.1f} {R1/p1:.5f} | {R2} {p2:.1f} {R2/p2:.5f} | {R1+R2} {p1+p2:.1f} {(R1+R2)/(p1+p2):.5f} | {(R1+R2-p1-p2)/math.sqrt(p1+p2):+.2f}")
            print(out[-1], flush=True)
    open("heur_check.txt", "w").write("\n".join(out) + "\n")

    # ---- extrapolation into the gap, with the MINIMAL singular series S = 2*C2 and only q <= 1e5 in R2 ----
    out = ["# Lower-end heuristic for the gap: S(N) replaced by its minimum 2*C2 = %.6f; R2 truncated to q <= 1e5 (so R_pred_min underestimates)." % (2 * C2),
           "# N  lnN  R1_pred_min  R2_pred_min(q<=1e5)  R_pred_min  log10 P(R=0)=-R/ln10  |  simple formula 2C2*N/ln^2N"]
    e222 = math.exp(222.0)
    for N in [4.0e18, 4.000000002231369730e18, 1e19, 1e20, 1e25, 1e30, 1e40, 1e50, 1e60, 1e80, 1e96, e222]:
        s, p1, p2 = predict(N, P, qmax=100000, Sval=2 * C2)
        out.append(f"{N:.6e} {ln(N):.3f} {p1:.4e} {p2:.4e} {p1+p2:.4e} {-(p1+p2)/ln(10):.4e} | {2*C2*N/ln(N)**2:.4e}")
        print(out[-1], flush=True)
    N0 = 4.000000002231369730e18
    s, p1, p2 = predict(N0, P, qmax=100000, Sval=2 * C2)
    R0 = p1 + p2
    # sum over even N in [N0, e^222) of exp(-R(N)) <= (#N) * exp(-R(N0))  since R_pred_min is increasing in N
    log10_count = (222.0 - ln(2)) / ln(10) - R0 / ln(10)
    out.append(f"# expected number of counterexamples in the gap (independent-events model) <= 10^({log10_count:.4e})")
    out.append(f"# even with only the R1 (binary Goldbach) term: <= 10^({(222.0-ln(2))/ln(10) - p1/ln(10):.4e})")
    print(out[-2]); print(out[-1])
    open("heur_gap.txt", "w").write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
