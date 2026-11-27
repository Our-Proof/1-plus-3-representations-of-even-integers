# -*- coding: utf-8 -*-
"""V1 red team: exact (Fraction) exhaustive tests of Lemma 1 (3.1), Lemma 3 and Lemma 4 of A5's THEOREM.md.

Lemma 3:  B finite set of odd primes, a >= 1, g(q) = 1/(q-1).
          if e_{2a}(B) <= V(B) then for EVERY subset S of B:  V^+_{2a}(S) >= V^+_{2a}(B).
          unconditionally  V^+_{2a}(S) >= V(S) >= V(B) > 0.
(3.1):    V^-_{2a-1}(B) <= V(B) <= V^+_{2a}(B),  |V(B) - sum_{j<=J} (-1)^j e_j(B)| <= e_{J+1}(B).
Lemma 4:  e_j <= Lam^j/j!,  e_j >= Lam^j/j! - s2 Lam^{j-2}/(2 (j-2)!)  (j >= 2).

We test (i) all "interval" blocks {odd primes in [lo,hi)} with small endpoints, (ii) random prime sets,
and for each one ALL subsets S (up to 2^14).  We also report how often the hypothesis e_{2a}(B) <= V(B) fails and
whether the conclusion can then fail (to see that the hypothesis is not vacuous).
usage: python test_lemma3.py [seed]
"""
import sys, random, itertools
from fractions import Fraction as F
from math import factorial

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]

P = [p for p in primes_upto(4000) if p >= 3]

def esym(gs, J):
    e = [F(0)] * (J + 1); e[0] = F(1)
    for g in gs:
        for j in range(J, 0, -1):
            e[j] += e[j - 1] * g
    return e

def Vplus(e, J):            # sum_{j<=J} (-1)^j e_j
    return sum((-1) ** j * e[j] for j in range(J + 1))

stats = dict(sets=0, subsets=0, hyp_true=0, hyp_false=0, concl_fail_when_hyp_false=0, viol=0)

def check_set(B, amax=3):
    gs = [F(1, q - 1) for q in B]
    n = len(B)
    Jmax = 2 * amax + 2
    eB = esym(gs, Jmax)
    VB = F(1)
    for g in gs: VB *= (1 - g)
    Lam = sum(gs); s2 = sum(g * g for g in gs)
    # (3.1) and Lemma 4 on B
    for J in range(0, Jmax):
        part = Vplus(eB, J)
        if abs(VB - part) > eB[J + 1]:
            print("VIOLATION (3.1) remainder", B, J); stats["viol"] += 1
        if J % 2 == 0 and not (VB <= part): print("VIOLATION V<=V+", B, J); stats["viol"] += 1
        if J % 2 == 1 and not (part <= VB): print("VIOLATION V->=V", B, J); stats["viol"] += 1
    for j in range(0, Jmax + 1):
        up = Lam ** j / factorial(j)
        if not eB[j] <= up: print("VIOLATION Lemma4 upper", B, j); stats["viol"] += 1
        if j >= 2:
            lo = up - s2 * Lam ** (j - 2) / (2 * factorial(j - 2))
            if not eB[j] >= lo: print("VIOLATION Lemma4 lower", B, j); stats["viol"] += 1
    stats["sets"] += 1
    # subsets
    subs_e = []
    for mask in range(1 << n):
        sg = [gs[i] for i in range(n) if mask >> i & 1]
        e = esym(sg, 2 * amax)
        VS = F(1)
        for g in sg: VS *= (1 - g)
        subs_e.append((e, VS))
    stats["subsets"] += (1 << n)
    for a in range(1, amax + 1):
        hyp = eB[2 * a] <= VB
        VpB = Vplus(eB, 2 * a)
        fail = False
        for e, VS in subs_e:
            VpS = Vplus(e, 2 * a)
            if not (VpS >= VS >= VB > 0):
                print("VIOLATION unconditional V+(S)>=V(S)>=V(B)", B, a); stats["viol"] += 1
            if VpS < VpB:
                fail = True
        if hyp:
            stats["hyp_true"] += 1
            if fail:
                print("VIOLATION Lemma 3:", B, "a=", a); stats["viol"] += 1
        else:
            stats["hyp_false"] += 1
            if fail:
                stats["concl_fail_when_hyp_false"] += 1

def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    rng = random.Random(seed)
    # (i) interval blocks among the first 40 odd primes, size <= 13
    small = P[:40]
    for i in range(len(small)):
        for j in range(i + 1, min(len(small), i + 13) + 1):
            check_set(small[i:j])
    # (ii) random sets (sizes 1..12) from primes < 4000, biased to small primes
    for _ in range(1500):
        n = rng.randint(1, 12)
        pool = P[:rng.choice([8, 15, 30, 100, len(P)])]
        B = sorted(rng.sample(pool, min(n, len(pool))))
        check_set(B)
    # (iii) worst-case style: sets always containing 3,5,7 (largest g)
    for _ in range(300):
        n = rng.randint(0, 9)
        B = sorted(set([3, 5, 7] + rng.sample(P[3:40], n)))
        check_set(B)
    print("stats:", stats)
    print("RESULT:", "NO VIOLATION" if stats["viol"] == 0 else "VIOLATIONS FOUND")

if __name__ == "__main__":
    main()
