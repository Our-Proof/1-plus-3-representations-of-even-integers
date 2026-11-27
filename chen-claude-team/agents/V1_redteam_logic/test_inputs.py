# -*- coding: utf-8 -*-
"""V1 red team: numerical plausibility checks of the external inputs of A5's THEOREM.md in the computable range.
(not proofs; they can only detect a mis-transcribed constant / range)

Part A (E2, Rosser-Schoenfeld 1962):
   (RS-a)  sum_{p<=x} 1/p > loglog x + B - 1/(2 log^2 x)   (x > 1)
           sum_{p<=x} 1/p < loglog x + B + 1/(2 log^2 x)   (x >= 286)
   (RS-b)  pi(x) < x/log x (1 + 3/(2 log x))               (x > 1)
   checked at every prime below XMAX (worst points: upper bounds at x = p, lower bound at x -> p_{next}^-),
   plus the derived interval form (2.1) and the Stieltjes bound of (B7) on random intervals inside the table.
Part B (Lemma A = Grenie-Molteni Cor 1.2 specialised to Q(zeta_m)):
   |pi(x;m,a) - Li(x)/phi(m)| <= sqrt(x) [ c1(log x) l(m) + c0(log x) ]
   for all odd m <= MMAX (including non-squarefree m = q^2 d), all a coprime to m, x on a grid up to XB.
   Reports the largest observed ratio |error| / bound  (GRH-true data should give ratio < 1, typically << 1).
usage: python test_inputs.py
"""
import math, random, bisect

B_MERTENS = 0.26149721284764278375542683860869585905

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]

def partA(XMAX=10 ** 7):
    P = primes_upto(XMAX)
    S = 0.0; comp = 0.0          # Kahan
    bad = 0
    min_low = 1e9; min_up = 1e9; min_pi = 1e9
    pref = []
    for i, p in enumerate(P):
        yv = 1.0 / p - comp; t = S + yv; comp = (t - S) - yv; S = t
        pref.append(S)
        lx = math.log(p)
        # upper bound at x = p (x >= 286)
        if p >= 286:
            marg = (math.log(lx) + B_MERTENS + 0.5 / lx ** 2) - S
            min_up = min(min_up, marg * lx * lx)
            if marg <= 0: bad += 1; print("RS-a upper fails at", p)
        # lower bound just below the next prime
        if i + 1 < len(P):
            ln = math.log(P[i + 1])
            marg = S - (math.log(ln) + B_MERTENS - 0.5 / ln ** 2)
            min_low = min(min_low, marg * ln * ln)
            if marg < 0: bad += 1; print("RS-a lower fails before", P[i + 1])
        # pi(x) at x = p
        marg = (p / lx) * (1 + 1.5 / lx) - (i + 1)
        if marg <= 0: bad += 1; print("RS-b fails at", p)
        min_pi = min(min_pi, marg / (p / lx ** 2))
    # also lower bound for 1 < x < 2 (empty sum): need loglog x + B - 1/(2 log^2 x) < 0 on (1,2)
    for j in range(1, 2000):
        x = 1 + j / 2000.0; lx = math.log(x)
        if not (math.log(lx) + B_MERTENS - 0.5 / lx ** 2 < 0): bad += 1; print("RS-a lower fails on (1,2)", x)
    print("Part A: primes <= %d: %d;  min (upper margin)*log^2 x = %.4f (x>=286), min (lower margin)*log^2 x = %.4f,"
          " min RS-b margin/(x/log^2 x) = %.4f;  violations: %d" % (XMAX, len(P), min_up, min_low, min_pi, bad))
    # first x where the upper bound of RS-a fails if applied below 286 (to see that the 286 matters)
    S2 = 0.0; fails = []
    for p in P[:80]:
        S2 += 1.0 / p; lx = math.log(p)
        if S2 >= math.log(lx) + B_MERTENS + 0.5 / lx ** 2: fails.append(p)
    print("   primes p < 420 at which the UPPER bound fails (expect all < 286):", fails)
    # (2.1) interval form and the (B7) Stieltjes bound on random intervals [a,b) with 286 <= a < b <= XMAX
    rng = random.Random(7); bad2 = 0; worst21 = -1; worstB7 = -1
    for _ in range(4000):
        la = rng.uniform(math.log(286.0), math.log(XMAX) - 0.05); lb = rng.uniform(la + 0.01, math.log(XMAX))
        a = math.exp(la); b = math.exp(lb)
        i0 = bisect.bisect_left(P, a); i1 = bisect.bisect_left(P, b)        # primes a <= q < b
        s = (pref[i1 - 1] if i1 > 0 else 0.0) - (pref[i0 - 1] if i0 > 0 else 0.0)
        core = math.log(lb / la); eps = 0.5 / la ** 2 + 0.5 / lb ** 2
        if not (core - eps <= s <= core + eps): bad2 += 1; print("(2.1) fails", a, b, s, core, eps)
        worst21 = max(worst21, abs(s - core) / eps)
        # (B7): sum w(q)/q <= log(lb/la) - 1 + la/lb + w(a)/la^2,  w(q) = 1 - log q/log b (y = b)
        sw = math.fsum((1 - math.log(q) / lb) / q for q in P[i0:i1])
        bound = core - 1 + la / lb + (1 - la / lb) / la ** 2
        if not sw <= bound: bad2 += 1; print("(B7) Stieltjes bound fails", a, b, sw, bound)
        worstB7 = max(worstB7, (sw - (core - 1 + la / lb)) / ((1 - la / lb) / la ** 2))
        # (B7) count bound: sum w(q) <= (1/lb)[y/lb + 2.5y/lb^2 + 40y/lb^3 + 5 sqrt(y)/la^3]
        cw = math.fsum((1 - math.log(q) / lb) for q in P[i0:i1])
        cb = (1 / lb) * (b / lb + 2.5 * b / lb ** 2 + 40 * b / lb ** 3 + 5 * math.sqrt(b) / la ** 3)
        if not cw <= cb: bad2 += 1; print("(B7) count bound fails", a, b, cw, cb)
    print("   (2.1)/(B7) on 4000 random intervals: violations %d; max |sum - main|/eps = %.4f; max (B7 excess)/(allowed) = %.4f"
          % (bad2, worst21, worstB7))
    return bad + bad2

def Li(x, n=4000):
    # int_2^x dt/log t  by substitution t = e^s and composite Simpson
    a, b = math.log(2.0), math.log(x)
    if b <= a: return 0.0
    if n % 2: n += 1
    h = (b - a) / n
    f = lambda s: math.exp(s) / s
    tot = f(a) + f(b)
    for i in range(1, n):
        tot += (4 if i % 2 else 2) * f(a + i * h)
    return tot * h / 3

def partB(XB=2 * 10 ** 6, MMAX=255):
    P = primes_upto(XB)
    grid = sorted(set([2, 3, 5, 10, 30, 100, 193, 300, 1000, 3000, 10 ** 4, 3 * 10 ** 4, 10 ** 5, 3 * 10 ** 5, 10 ** 6, XB]
                      + [int(10 ** (0.25 * j)) for j in range(2, 26)]))
    grid = [x for x in grid if 2 <= x <= XB]
    Livals = {x: Li(x) for x in grid}
    def ell(m):
        r = math.log(m); t = m; q = 3
        while t > 1:
            if t % q == 0:
                r -= math.log(q) / (q - 1)
                while t % q == 0: t //= q
            q += 2
        return r
    def phi(m):
        r = m; t = m; q = 3
        while t > 1:
            if t % q == 0:
                r = r // q * (q - 1)
                while t % q == 0: t //= q
            q += 2
        return r
    worst = (0.0, None); bad = 0
    mods = list(range(1, MMAX + 1, 2)) + [3 * 3 * 5 * 7, 7 * 7 * 15, 11 * 11 * 3, 5 * 5 * 5 * 3, 13 * 13, 13 * 13 * 3, 1001, 3003, 15015,
                                         23 * 23, 29 * 29 * 3, 101 * 101, 1009, 10007, 100003, 1000003, 3000017]
    for m in mods:
        if m % 2 == 0: continue
        ph = phi(m); lm = ell(m) if m > 1 else 0.0
        cnt = [0] * m
        gi = 0; pi_ = 0
        for x in grid:
            while pi_ < len(P) and P[pi_] <= x:
                cnt[P[pi_] % m] += 1; pi_ += 1
            lx = math.log(x)
            c0 = lx / (8 * math.pi) + 1 / (4 * math.pi) + 6 / lx
            c1 = 1 / (2 * math.pi) + 3 / lx
            bound = math.sqrt(x) * (c1 * lm + c0)
            main = Livals[x] / ph
            # worst residue among classes coprime to m
            if m <= 3000:
                devs = [abs(cnt[a] - main) for a in range(m) if math.gcd(a, m) == 1]
                dev = max(devs)
            else:
                dev = max(abs(max(cnt) - main), main)       # classes with 0 or max primes
            ratio = dev / bound
            if ratio > worst[0]: worst = (ratio, (m, x))
            if ratio > 1: bad += 1; print("Lemma A numerically violated?! m=%d x=%d ratio=%.3f" % (m, x, ratio))
    print("Part B: odd moduli tested: %d, x-grid up to %d: max |pi(x;m,a)-Li/phi|/E(x,m) = %.4f at (m,x)=%s; violations: %d"
          % (len(mods), XB, worst[0], worst[1], bad))
    return bad

if __name__ == "__main__":
    b1 = partA()
    b2 = partB()
    print("RESULT:", "NO VIOLATION" if b1 + b2 == 0 else "VIOLATIONS")
