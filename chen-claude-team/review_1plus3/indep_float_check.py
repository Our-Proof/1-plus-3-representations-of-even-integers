"""Independent floating-point sanity check of the 1+3 paper (lead review, 2026-11-27).

Written from the paper's definitions only (Sections 3-5), without importing or
reading the authors' bin-grouped code paths.  NOT rigorous (plain floats, no
outward rounding); its purpose is to catch implementation errors.  For each cell:
  - per-prime Rosser recurrences (4.4)/(4.5) with exact costs (no bin grouping),
  - per-prime support counts,
  - W-sum with exact w(q)=1-log q/log y per prime up to e^18, smooth estimate beyond,
  - net = V*B - M2 - J(a) - 0.54 a e^{-a/2} C, compared against the certificate.
"""
import math, sys
from fractions import Fraction as Q

EXACT = 18.0
LIM = int(math.exp(EXACT))


def odd_primes(n):
    s = bytearray(b"\1") * (n + 1)
    s[0:2] = b"\0\0"
    for p in range(2, math.isqrt(n) + 1):
        if s[p]:
            s[p * p::p] = bytes((n - p * p) // p + 1)
    return [p for p in range(3, n + 1, 2) if s[p]]


PR = odd_primes(LIM)


def cost(p, h):
    j = math.ceil(math.log(p) / h)
    # e^{(j-1)h} < p <= e^{jh}; guard float edge
    if math.exp((j - 1) * h) >= p:
        j -= 1
    if math.exp(j * h) < p:
        j += 1
    return j


def cell(a, b, Z, Y, K, h):
    lam = 4 - b / (Y * h)
    z = math.exp(Z * h)
    y = math.exp(Y * h)
    sieve = [p for p in PR if p <= z]
    Tp = [0.0] * (K + 1)
    Tm = [0.0] * (K + 1)
    Cp = [1] * (K + 1)
    Cm = [1] * (K + 1)
    V = 1.0
    for p in sieve:  # increasing order: p is the largest prime so far
        g = 1.0 / (p - 1)
        j = cost(p, h)
        nTp = Tp[:]; nTm = Tm[:]; nCp = Cp[:]; nCm = Cm[:]
        for k in range(K + 1):
            if k > 3 * j:
                nTp[k] += g * Tm[k - j]
                nCp[k] += Cm[k - j]
            else:
                nTp[k] += g * V
            if k >= j:
                nTm[k] += g * Tp[k - j]
                nCm[k] += Cp[k - j]
        Tp, Tm, Cp, Cm = nTp, nTm, nCp, nCm
        V *= 1 - g
    lower_over_V = 1 - Tm[K] / V
    # W-sum over z < q <= y
    wsum = 0.0
    wcount = 0.0
    logy = Y * h
    for q in PR:
        if q <= z:
            continue
        if q > y:
            break
        j = cost(q, h)
        w = 1 - math.log(q) / logy
        wsum += w / (q - 1) * (1 + Tp[K - j] / V)
        wcount += w * Cp[K - j]
    if y > LIM:  # smooth estimate per bin beyond e^18 (sanity only)
        j0 = math.floor(EXACT / h) + 1
        for j in range(j0, Y + 1):
            u, v = max((j - 1) * h, EXACT), j * h
            if v <= u:
                continue
            gm = math.log(v / u)                      # sum 1/p over (e^u, e^v]
            cnt = (math.exp(v) - math.exp(u)) / ((u + v) / 2)
            tm = (u + v) / 2
            w = 1 - tm / logy
            wsum += w * gm * (1 + Tp[K - j] / V)
            wcount += w * cnt * Cp[K - j]
    weighted_over_V = wsum / lam
    M2 = sum(1.0 / (q * (q - 1)) for q in PR if q > z and q <= 10**6) + 1e-6
    J = 0.54 * a * math.exp(-a / 4) + 2 * a / (math.exp(a / 4) - 1) + 4 * a * math.exp(-a / 2)
    C = min(math.exp(K * h), Cm[K] + wcount / lam)
    AP = 0.54 * a * math.exp(-a / 2) * C
    net = V * (lower_over_V - weighted_over_V) - M2 - J - AP
    return dict(net=net, lower=lower_over_V, weighted=weighted_over_V, V=V, M2=M2, J=J, AP=AP,
                Cm=Cm[K], C=C)


def tail():
    a_, b_, th, r = 0.06, 0.425, 0.47, 23 / 4
    eps, C1, C2 = 1 / 76, 559, 559
    g = 0.5772156649015329
    eg = math.exp(g)
    f4 = eg / 2 * math.log(3)
    n = 200000
    I = sum(math.log(2 + (i + 0.5) / n - 1) / (2 + (i + 0.5) / n) for i in range(n)) / n
    F4 = eg / 2 * (1 + I)
    h = lambda s: 3 * math.exp(-s) / s
    ell = f4 - eps * C2 * math.e**2 * h(th / a_)
    ustar = F4 + eps * C1 * math.e**2 * h(r)
    lam = 4 - 1 / b_
    m = 400000
    S = 0.0
    for i in range(m):
        x = a_ + (b_ - a_) * (i + 0.5) / m
        S += (1 - x / b_) * (1 + eps) * max(1, r * a_ / (th - x)) / x
    S *= (b_ - a_) / m
    weighted = ustar / lam * S
    return dict(F4=F4, f4=f4, ell=ell, ustar=ustar, weighted=weighted, net=ell - weighted,
                R3_const=(ell - weighted) * 0.74 / (2 * a_))


if __name__ == "__main__":
    # (a, b, h, z*, y*, d*) as in Table 1 / BANDS; Z,Y,K = floor(rate*a/h)
    picks = [("42.83", "43.60", "0.0625", ".089", ".412", ".486"),
             ("58.95", "60", "0.0625", ".089", ".412", ".486"),
             ("60", "61.5", "0.125", ".092", ".408", ".477"),
             ("125.61", "128.75", "0.125", ".092", ".408", ".477")]
    for a, b, h, zs, ys, ds in picks:
        aQ, hQ = Q(a), Q(h)
        Z, Y, K = (int(Q(zs) * aQ / hQ), int(Q(ys) * aQ / hQ), int(Q(ds) * aQ / hQ))
        res = cell(float(aQ), float(Q(b)), Z, Y, K, float(hQ))
        print(f"[{a},{b}] Z/Y/K={Z}/{Y}/{K} " + " ".join(f"{k}={v:.9g}" for k, v in res.items()), flush=True)
    print("tail:", " ".join(f"{k}={v:.9g}" for k, v in tail().items()))
