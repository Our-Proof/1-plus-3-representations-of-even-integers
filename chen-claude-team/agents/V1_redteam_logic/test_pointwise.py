# -*- coding: utf-8 -*-
"""V1 red team: independent brute-force test of the combinatorial core of A5's THEOREM.md
   (written from the text of sections 3-5, not from A5's selftest.py).

For random configurations (even N, N_b >= N, k, y, z1, contiguous Bonferroni blocks with a_i >= 0) we check,
for EVERY integer 1 <= n < 3N (the pointwise claim is for all positive integers):
  (P1)  X(n) <= 1[good(n)]                         (Proposition 1), X computed from the divisor expansion (5.1)
        by explicit enumeration of D_0, D_i  (so Lemma 1's closed forms are tested too, against C(m-1,J) formulas);
  (P2)  p prime, p <= N, p !| N, n = N-p != 1, good(n)  ==>  n >= 2 and Omega(n) <= k     (Proposition 2);
  (P2') gcd(n,N) = 1, 1 <= n < N_b, good(n) ==> Omega(n) <= k   (Lemma 5 as used; n = 1 has Omega = 0);
  (P3)  (4.1):  #{p <= N : p !| N, N-p >= 2, Omega(N-p) <= k} >= sum_{p<=N} X(N-p) - omega(N) - 1;
  (P4)  the modulus expansion:  sum_{p<=N} X(N-p) = sum_{d in D} mu(d) pi(N;d,N)
                                 - (1/lam) sum_{q in Q} sum_{j>=1} w(q) sum_{d in D_0} mu(d) pi(N;q^j d,N),
        together with: every modulus is odd and coprime to N;
  (P5)  the main-term coefficient identities:  sum_{d in D_0} mu(d)/phi(d) = prod V^+_{2a_i}(S_i),
        sum_{d in D_i} mu(d)/phi(d) = - e_{2a_i+1}(S_i) prod_{j != i} V^+_{2a_j}(S_j)   (exact Fractions);
  (P6)  the trivial bound of step (b): for each (q,j):  sum_{d in D_0} mu(d) pi(N;q^j d,N) <= (N/q^j) exp(sum_{3<=q'<z1} 1/q').
Also N = 4,6,...,60 are all run with several parameter sets (edge cases: N a power of 2, N with many odd prime factors,
primes of the blocks / of the weighted block dividing N).
usage: python test_pointwise.py [seed] [nconfig]
"""
import sys, math, random, itertools
from fractions import Fraction as F

def sieve_spf(n):
    spf = list(range(n + 1))
    for i in range(2, int(n ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j: spf[j] = i
    return spf

MAXN = 40000
SPF = sieve_spf(3 * MAXN + 10)
PR = [i for i in range(2, 3 * MAXN + 10) if SPF[i] == i]

def factor(n):
    f = {}
    while n > 1:
        p = SPF[n]; f[p] = f.get(p, 0) + 1; n //= p
    return f

def run_config(N, Nb, k, y, bounds, avec, stats, verbose=False):
    """bounds: z1 = b_2 > b_3 > ... > b_{r+1} = 3 (reals); avec: a_2..a_r"""
    ly = math.log(y)
    lam = (k + 1) - math.log(Nb) / ly
    if lam <= 1e-9: return None
    z1 = bounds[0]
    assert 3 < z1 < y and bounds[-1] == 3
    oddp = [q for q in PR if 3 <= q < z1]
    blocksB = []
    for i in range(len(avec)):
        hi, lo = bounds[i], bounds[i + 1]
        blocksB.append([q for q in oddp if lo <= q < hi])
    assert sorted(q for b in blocksB for q in b) == oddp          # blocks partition odd primes < z1
    S = [[q for q in b if N % q != 0] for b in blocksB]
    Q0 = [q for q in PR if z1 <= q < y]
    Q = [q for q in Q0 if N % q != 0]
    w = {q: 1.0 - math.log(q) / ly for q in Q}
    # explicit divisor sets
    def divs(prs, lo, hi):
        res = []
        for j in range(lo, hi + 1):
            for c in itertools.combinations(prs, j):
                d = 1
                for q in c: d *= q
                res.append((d, -1 if j % 2 else 1))
        return res
    D0 = [(1, 1)]
    for prs, a in zip(S, avec):
        D0 = [(d * e, s * t) for d, s in D0 for e, t in divs(prs, 0, 2 * a)]
    Di = []
    for i, (prs, a) in enumerate(zip(S, avec)):
        cur = [(1, 1)]
        for j, (prs2, a2) in enumerate(zip(S, avec)):
            cur = [(d * e, s * t) for d, s in cur for e, t in (divs(prs2, 2 * a2 + 1, 2 * a2 + 1) if j == i else divs(prs2, 0, 2 * a2))]
        Di.append(cur)
    Dall = D0 + [x for c in Di for x in c]
    if len(Dall) > 4000: return None
    allS = set(q for b in S for q in b)
    Sset = [set(b) for b in S]
    tol = 1e-9
    def parts(n):
        f = factor(n)
        s = 0.0
        for q, e in f.items():
            if q in w: s += e * w[q]
        xtop = 1.0 - s / lam
        return f, xtop
    def Xdirect(n, f, xtop):
        # (5.1) by explicit enumeration:  X = sum_{d in D, d|n} mu(d) - (1/lam) sum_q sum_j w(q) sum_{d in D0, q^j d|n} mu(d)
        sD = sum(s for d, s in Dall if n % d == 0)
        sD0 = sum(s for d, s in D0 if n % d == 0)
        return sD - (1.0 - xtop) * sD0
    def Xclosed(n, f, xtop):
        ys, xs = [], []
        for Sb, a in zip(Sset, avec):
            m = sum(1 for q in f if q in Sb)
            if m == 0: yv = xv = 1
            else:
                yv = math.comb(m - 1, 2 * a); xv = -math.comb(m - 1, 2 * a + 1)
            ys.append(yv); xs.append(xv)
        prod = 1
        for v in ys: prod *= v
        val = xtop * prod
        for i in range(len(ys)):
            pr = 1
            for j in range(len(ys)):
                if j != i: pr *= ys[j]
            val -= (ys[i] - xs[i]) * pr
        return val
    def good(f, xtop):
        return all(q not in allS for q in f) and xtop > 0
    nviol = 0
    for n in range(1, 3 * N):
        f, xtop = parts(n)
        if xtop > 1 + tol: nviol += 1; print("xtop>1", N, n)
        xd = Xdirect(n, f, xtop); xc = Xclosed(n, f, xtop)
        if abs(xd - xc) > 1e-7 * (1 + abs(xd)): nviol += 1; print("expansion mismatch", N, n, xd, xc)
        g = good(f, xtop)
        if abs(xtop) < 1e-9: stats["near_tie"] += 1
        if xd > (1.0 if g else 0.0) + tol:
            nviol += 1; print("VIOLATION P1: N=%d n=%d X=%r good=%r" % (N, n, xd, g))
        if g and n < Nb and math.gcd(n, N) == 1:
            Om = sum(f.values())
            if Om > k:
                nviol += 1; print("VIOLATION P2': N=%d Nb=%r n=%d Omega=%d k=%d" % (N, Nb, n, Om, k))
            if Om == k: stats["tight"] += 1
        stats["n_checked"] += 1
    # sums over primes
    primesN = [p for p in PR if p <= N]
    tot = 0.0; cnt = 0; cnt_good = 0
    for p in primesN:
        n = N - p
        if n < 1: nviol += 1; print("n<1 ?!", N, p); continue
        f, xtop = parts(n)
        tot += Xdirect(n, f, xtop)
        if N % p != 0 and n != 1 and good(f, xtop):
            cnt_good += 1
            if not (n >= 2 and sum(f.values()) <= k):
                nviol += 1; print("VIOLATION P2", N, p)
        if N % p != 0 and n >= 2 and sum(f.values()) <= k: cnt += 1
    omN = len(factor(N))
    if not (cnt >= cnt_good and cnt_good >= tot - omN - 1 - 1e-7):
        nviol += 1; print("VIOLATION P3 (4.1): N=%d cnt=%d good=%d sumX=%r omega=%d" % (N, cnt, cnt_good, tot, omN))
    # (P4) modulus expansion
    def piN(m):
        if math.gcd(m, 2 * N) != 1:
            print("modulus not odd/coprime to N:", m, N); return float("nan")
        return sum(1 for p in primesN if (N - p) % m == 0)
    cache = {}
    def pic(m):
        if m not in cache: cache[m] = piN(m)
        return cache[m]
    exp_tot = sum(s * pic(d) for d, s in Dall)
    sumrec = sum(1.0 / q for q in oddp)
    for q in Q:
        qj = q
        while qj < 3 * N:                       # terms with q^j d >= N vanish; go a bit beyond to test that too
            inner = sum(s * pic(qj * d) for d, s in D0)
            exp_tot -= w[q] / lam * inner
            if inner > N / qj * math.exp(sumrec) + 1e-9:
                nviol += 1; print("VIOLATION P6 trivial bound", N, q, qj)
            qj *= q
    if abs(exp_tot - tot) > 1e-6 * (1 + abs(tot)):
        nviol += 1; print("VIOLATION P4 expansion: N=%d direct=%r moduli=%r" % (N, tot, exp_tot))
    # (P5) exact main-term coefficients
    def esym(gs, J):
        e = [F(0)] * (J + 1); e[0] = F(1)
        for g in gs:
            for j in range(J, 0, -1): e[j] += e[j - 1] * g
        return e
    def phi(d):                      # d is a squarefree product of odd primes < z1
        r = 1
        for q in oddp:
            if d % q == 0: r *= (q - 1); d //= q
        assert d == 1
        return r
    Vp = []
    eodd = []
    for prs, a in zip(S, avec):
        e = esym([F(1, q - 1) for q in prs], 2 * a + 1)
        Vp.append(sum((-1) ** j * e[j] for j in range(2 * a + 1)))
        eodd.append(e[2 * a + 1])
    prodV = F(1)
    for v in Vp: prodV *= v
    if sum(F(s, phi(d)) for d, s in D0) != prodV: nviol += 1; print("VIOLATION P5a", N)
    for i, cur in enumerate(Di):
        rest = F(1)
        for j, v in enumerate(Vp):
            if j != i: rest *= v
        if sum(F(s, phi(d)) for d, s in cur) != -eodd[i] * rest: nviol += 1; print("VIOLATION P5b", N, i)
    if any(v <= 0 for v in Vp): nviol += 1; print("V+ <= 0 ?!", N)
    stats["configs"] += 1
    stats["viol"] += nviol
    if verbose:
        print("N=%d Nb=%.1f k=%d y=%.2f lam=%.3f z1=%.2f blocks=%s a=%s |D|=%d |Q|=%d sumX=%.4f good=%d cnt=%d viol=%d"
              % (N, Nb, k, y, lam, z1, [len(b) for b in S], avec, len(Dall), len(Q), tot, cnt_good, cnt, nviol))
    return nviol

def random_config(rng, N):
    k = rng.choice([1, 2, 3, 3, 4, 4, 5])
    Nb = N * rng.choice([1.0, 1.0, 1.0001, 1.3, 2.0])
    # y must satisfy lam = k+1 - log Nb/log y > 0  <=>  y > Nb^{1/(k+1)}
    ymin = Nb ** (1.0 / (k + 1))
    y = ymin * math.exp(rng.uniform(0.01, 1.5))
    if y <= 3.5: y = rng.uniform(3.6, 12.0)
    z1 = rng.uniform(3.01, min(y - 0.01, 45.0))
    # random cut points between 3 and z1
    ncut = rng.randint(0, 3)
    cuts = sorted([rng.uniform(3.0, z1) for _ in range(ncut)], reverse=True)
    bounds = [z1] + cuts + [3]
    avec = [rng.choice([0, 0, 1, 1, 2, 3]) for _ in range(len(bounds) - 1)]
    return N, Nb, k, y, bounds, avec

def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    ncfg = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    rng = random.Random(seed)
    stats = dict(configs=0, viol=0, n_checked=0, near_tie=0, tight=0)
    # (a) all small even N = 4..60 with several parameter sets each
    for N in range(4, 62, 2):
        for _ in range(12):
            cfg = random_config(rng, N)
            run_config(*cfg, stats)
    # (b) special N
    specials = [2 ** e for e in range(3, 14)] + [2 * 3 * 5 * 7, 2 * 3 * 5 * 7 * 11, 2 * 3 * 5 * 7 * 11 * 13, 2 * 11 * 13 * 17,
                2 * 23 * 29, 2 * 3 * 3 * 3 * 3 * 3, 4 * 25 * 49, 2 * 7 * 7 * 7, 2 * 19 * 31, 2 * 37 * 41, 6 * 1009, 2 * 4999]
    for N in specials:
        for _ in range(6):
            cfg = random_config(rng, N)
            run_config(*cfg, stats, verbose=(rng.random() < 0.15))
    # (c) random even N
    done = 0
    while done < ncfg:
        N = 2 * rng.randint(2, rng.choice([50, 500, 3000, 6000]))
        cfg = random_config(rng, N)
        r = run_config(*cfg, stats, verbose=(done % 40 == 0))
        if r is not None: done += 1
    print("stats:", stats)
    print("RESULT:", "NO VIOLATION" if stats["viol"] == 0 else "VIOLATIONS FOUND")

if __name__ == "__main__":
    main()
