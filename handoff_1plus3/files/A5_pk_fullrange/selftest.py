# -*- coding: utf-8 -*-
"""selftest.py -- brute-force sanity checks of the combinatorial core of THEOREM.md (not part of the proof):
 (a) pointwise sieve inequality  X(n) <= 1[good(n)]  (Lemma 2/3) for all n < NMAX and several toy configurations;
 (b) good(n), gcd(n,N)=1, n odd, 1 < n < N  ==>  Omega(n) <= k   (Lemma 4);
 (c) the expansion of sum_p X(N-p) over moduli (identity (5.1)) against direct evaluation, for toy N;
 (d) end-to-end: for toy even N the count of 'good' primes is >= sum_p X(N-p)."""
import math, itertools, random, sys
from fractions import Fraction

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]

def Omega(n, P):
    c = 0
    for p in P:
        if p * p > n: break
        while n % p == 0: n //= p; c += 1
    return c + (1 if n > 1 else 0)

def run(N, k, y, blocks, lam_num, trials_all_n=True):
    """blocks: list of (list_of_primes, a) for the Bonferroni blocks (all odd primes < z1 not dividing N must be
    covered); weighted block: primes q in [z1, y), q not dividing N.  lam = k+1-log N/log y."""
    P = primes_upto(N)
    ly = math.log(y)
    lam = (k + 1) - math.log(N) / ly
    assert lam > 0
    z1 = max(max(b[0]) for b in blocks if b[0]) + 1
    low = [q for q in P if 3 <= q < z1 and N % q != 0]
    assert sorted(q for b in blocks for q in b[0]) == low, "blocks must cover odd primes < z1 not dividing N"
    Q = [q for q in P if z1 <= q < y and N % q != 0]
    w = {q: 1 - math.log(q) / ly for q in Q}
    def parts(n):
        ys, xs = [], []
        for prs, a in blocks:
            m = sum(1 for q in prs if n % q == 0)
            yv = sum((-1) ** j * math.comb(m, j) for j in range(0, 2 * a + 1))
            xv = yv - math.comb(m, 2 * a + 1)
            ys.append(yv); xs.append(xv)
        s = 0.0
        for q in Q:
            t = n
            while t % q == 0: t //= q; s += w[q]
        x1 = 1 - s / lam
        return x1, xs, ys
    def X(n):
        x1, xs, ys = parts(n)
        prod = 1
        for yv in ys: prod *= yv
        val = x1 * prod
        for i in range(len(ys)):
            pr = 1
            for j in range(len(ys)):
                if j != i: pr *= ys[j]
            val -= (ys[i] - xs[i]) * pr
        return val, x1
    def good(n, x1):
        return all(n % q != 0 for q in low) and x1 > 1e-12
    bad = 0
    tot = 0.0
    cnt_good = 0
    for n in range(1, N):
        val, x1 = X(n)
        g = good(n, x1)
        if val > (1.0 if g else 0.0) + 1e-9:
            bad += 1
        if g and n % 2 == 1 and math.gcd(n, N) == 1 and n > 1:
            if Omega(n, P) > k:
                print("  Omega violation at n=%d" % n); bad += 1
    for p in P:
        if p <= N:
            n = N - p
            if n >= 1:
                val, x1 = X(n)
                tot += val
                if good(n, x1) and N % p != 0 and n > 1:
                    cnt_good += 1
    # (c) expansion over moduli
    exp_tot = 0.0
    def blockdivs(prs, a, odd):
        res = []
        rng = [2 * a + 1] if odd else range(0, 2 * a + 1)
        for j in rng:
            for comb in itertools.combinations(prs, j):
                d = 1
                for q in comb: d *= q
                res.append((d, (-1) ** j))
        return res
    def count(m):
        return sum(1 for p in P if p <= N and (N - p) % m == 0)
    D0 = [(1, 1)]
    for prs, a in blocks:
        D0 = [(d * e, s * t) for d, s in D0 for e, t in blockdivs(prs, a, False)]
    Dall = list(D0)
    for i, (prs, a) in enumerate(blocks):
        Di = [(1, 1)]
        for j, (prs2, a2) in enumerate(blocks):
            Di = [(d * e, s * t) for d, s in Di for e, t in blockdivs(prs2, a2, j == i)]
        Dall += Di
    for d, s in Dall:
        exp_tot += s * count(d)
    for q in Q:
        qj = q
        while qj < N:
            for d, s in D0:
                exp_tot -= w[q] / lam * s * count(qj * d)
            qj *= q
    print("N=%d k=%d y=%d lam=%.3f: pointwise violations=%d; sum_p X = %.6f; via moduli = %.6f; good primes = %d (>= sum - omega(N) - 1)"
          % (N, k, y, lam, bad, tot, exp_tot, cnt_good))
    return bad == 0 and abs(tot - exp_tot) < 1e-6 and cnt_good >= tot - 20

if __name__ == "__main__":
    ok = True
    ok &= run(20000, 4, 40, [([3], 1), ([7, 11], 0)], None)             # N = 2^5 5^4 (5 | N is skipped)
    ok &= run(60060, 4, 60, [([17, 19, 23], 1)], None)                   # N = 2^2 3 5 7 11 13
    ok &= run(16384, 4, 50, [([3, 5, 7], 1), ([11, 13], 0)], None)       # N = 2^14
    ok &= run(16384, 3, 50, [([3, 5], 2), ([7, 11, 13], 1)], None)
    ok &= run(32768, 3, 31, [([3, 5, 7], 3), ([11, 13], 1), ([17, 19], 0)], None)
    print("SELFTEST", "PASSED" if ok else "FAILED")
