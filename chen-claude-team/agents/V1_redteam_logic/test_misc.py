# -*- coding: utf-8 -*-
"""V1 red team: small auxiliary inequalities used in A5's THEOREM.md, tested numerically / exhaustively.
 (M1) Lemma 2 (Weierstrass-type composition) on random reals with x_i possibly very negative and y_i possibly >> 1,
      plus the exact way it is used in Proposition 1 (delta_1 = 1[x_top>0], y_1 = 1, x_1 = x_top <= 1).
      Also: the lemma FAILS if some y_i < delta_i or delta_i < 0 or x_i > delta_i (shows which hypotheses matter).
 (M2) Lemma 1: sum_{j<=J} (-1)^j C(m,j) = (-1)^J C(m-1,J), and C(m-1,J) <= C(m,J+1).
 (M3) (T9): sum_{j<=2a} h^j/j! <= h^{2a} for h >= 3, 2a >= 2;  C(n,2a+1)/sum_{j<=2a} C(n,j) <= n.
 (M4) Li(N) >= N/L + N/L^2 - 3  and  >= N/L when N/L^2 >= 3  (Simpson for Li, several N).
 (M5) q/(q-1)^2 <= 1/q + 3/q^2 (q >= 5);  -log(1-g) <= g + g^2 (0 < g <= 1/2);
      c0(L) e^{-L/2}, c1(L) e^{-L/2}, (L/log2+1) e^{-L} decreasing for L >= 42;  c0(L) + c1(L) L <= 0.2 L + 4 (L >= 1e5).
 (M6) discriminant exponent l(m): l(q^j d) <= j log q + l(d);  l(m) <= log m;  spot values (m = 3, 9, 15, 45).
usage: python test_misc.py
"""
import math, random
from fractions import Fraction as F

rng = random.Random(11)
bad = 0

# (M1)
cnt = 0; fails_when_hyp_broken = 0
for _ in range(200000):
    r = rng.randint(1, 6)
    ys = [rng.choice([0.0, 1.0, rng.uniform(0, 3), rng.uniform(0, 50)]) for _ in range(r)]
    ds = [rng.choice([0.0, y, rng.uniform(0, y)]) for y in ys]
    xs = [d - rng.choice([0.0, rng.uniform(0, 1), rng.uniform(0, 100)]) for d in ds]
    lhs = 1.0
    for d in ds: lhs *= d
    P = 1.0
    for y in ys: P *= y
    rhs = P
    for i in range(r):
        pr = 1.0
        for j in range(r):
            if j != i: pr *= ys[j]
        rhs -= (ys[i] - xs[i]) * pr
    if lhs < rhs - 1e-9 * (1 + abs(rhs) + abs(lhs)): bad += 1; print("Lemma 2 VIOLATION", ys, ds, xs)
    cnt += 1
# hypothesis-breaking example: x_i > delta_i
ys, ds, xs = [1.0, 1.0], [0.0, 1.0], [0.5, 1.0]
lhs = ds[0] * ds[1]; rhs = ys[0] * ys[1] - (ys[0] - xs[0]) * ys[1] - (ys[1] - xs[1]) * ys[0]
print("(M1) Lemma 2: %d random tests, violations so far %d; with x_1 > delta_1 the inequality fails as expected: %s" % (cnt, bad, lhs < rhs))
# Prop 1 usage: x_top in (-inf, 1], y_i = C(m-1,2a) >= 0, x_i = -C(m-1,2a+1) (m>=1) or 1 (m=0)
for _ in range(200000):
    r = rng.randint(1, 5)
    xtop = rng.choice([1.0, rng.uniform(0, 1), -rng.uniform(0, 30), 0.0])
    ms = [rng.choice([0, 0, 0, 1, 2, 3, 5, 8]) for _ in range(r)]
    aa = [rng.randint(0, 3) for _ in range(r)]
    ys = [1 if m == 0 else math.comb(m - 1, 2 * a) for m, a in zip(ms, aa)]
    xs = [1 if m == 0 else -math.comb(m - 1, 2 * a + 1) for m, a in zip(ms, aa)]
    prod = 1
    for y in ys: prod *= y
    X = xtop * prod
    for i in range(r):
        pr = 1
        for j in range(r):
            if j != i: pr *= ys[j]
        X -= (ys[i] - xs[i]) * pr
    good = all(m == 0 for m in ms) and xtop > 0
    if X > (1 if good else 0) + 1e-9: bad += 1; print("Prop 1 VIOLATION", xtop, ms, aa, X)
print("      Prop 1 abstract form: 200000 random tests done, total violations %d" % bad)

# (M2)
for m in range(1, 40):
    for J in range(0, 45):
        s = sum((-1) ** j * math.comb(m, j) for j in range(J + 1))
        if s != (-1) ** J * math.comb(m - 1, J): bad += 1; print("Lemma 1 identity fails", m, J)
        if math.comb(m - 1, J) > math.comb(m, J + 1): bad += 1; print("C(m-1,J)<=C(m,J+1) fails", m, J)
print("(M2) Lemma 1 identity: checked m<40, J<45; violations %d" % bad)

# (M3)
for h in [3, 3.0001, 3.5, 4, 5, 7, 10, 30, 287, 1e4, 1e9]:
    for a in range(1, 40):
        lhs = sum(F(h).limit_denominator(10 ** 6) ** j / math.factorial(j) for j in range(2 * a + 1)) if h < 100 else None
        if lhs is not None:
            if lhs > F(h).limit_denominator(10 ** 6) ** (2 * a): bad += 1; print("(T9) cnt bound fails", h, a)
        else:
            # log domain
            ls = [j * math.log(h) - math.lgamma(j + 1) for j in range(2 * a + 1)]
            mx = max(ls); tot = mx + math.log(sum(math.exp(l - mx) for l in ls))
            if tot > 2 * a * math.log(h): bad += 1; print("(T9) cnt bound fails", h, a)
for n in range(0, 60):
    for a in range(0, 12):
        num = math.comb(n, 2 * a + 1); den = sum(math.comb(n, j) for j in range(2 * a + 1))
        if num > n * den: bad += 1; print("odd/cnt <= n fails", n, a)
print("(M3) (T9) counting inequalities: violations %d" % bad)

# (M4)
def Li(x, n=200000):
    a, b = math.log(2.0), math.log(x); h = (b - a) / n
    tot = math.exp(a) / a + math.exp(b) / b
    for i in range(1, n):
        s = a + i * h; tot += (4 if i % 2 else 2) * math.exp(s) / s
    return tot * h / 3
for N in [4.0, 10.0, 100.0, 1e4, 1e6, 1e9, 1e12, 4e18, 1e30, 1e100]:
    L = math.log(N); li = Li(N)
    ok1 = li >= N / L + N / L ** 2 - 3 - 1e-9 * li
    ok2 = (N / L ** 2 < 3) or li >= N / L
    if not (ok1 and ok2):
        if L >= 42:            # the theorem only claims/uses this for L >= 42 (cells) resp. L >= 1e5 (tail)
            bad += 1; print("Li bound fails at", N)
        else:
            print("      (informational, outside the range where the theorem uses it: Li bound N/L+N/L^2-3 fails at N=%g)" % N)
print("(M4) Li lower bounds: violations %d" % bad)

# (M5)
for q in range(5, 5000):
    if q / (q - 1.0) ** 2 > 1.0 / q + 3.0 / q ** 2 + 1e-18: bad += 1; print("q/(q-1)^2 bound fails", q)
for i in range(1, 5001):
    g = 0.5 * i / 5000
    if -math.log1p(-g) > g + g * g + 1e-15: bad += 1; print("-log(1-g) bound fails", g)
c0 = lambda L: L / (8 * math.pi) + 1 / (4 * math.pi) + 6 / L
c1 = lambda L: 1 / (2 * math.pi) + 3 / L
prev = None
L = 42.0
while L < 3000:
    cur = (math.log(c0(L)) - L / 2, math.log(c1(L)) - L / 2, math.log(L / math.log(2) + 1) - L)
    if prev is not None and any(c > p for c, p in zip(cur, prev)): bad += 1; print("monotonicity fails at", L)
    prev = cur; L += 0.01
for L in [1e5, 1.0001e5, 1e6, 1e9, 1e15]:
    if c0(L) + c1(L) * L > 0.2 * L + 4: bad += 1; print("0.2L+4 fails", L)
print("(M5) elementary inequalities / monotonicity: violations %d" % bad)

# (M6)
def ell(m):
    r = math.log(m); t = m; p = 3
    while t > 1:
        if t % p == 0:
            r -= math.log(p) / (p - 1)
            while t % p == 0: t //= p
        p += 2
    return r
# known discriminants: Q(zeta_3): 3 ; Q(zeta_9): 3^9 ; Q(zeta_15): 3^4 5^6 ; Q(zeta_5): 5^3 ; Q(zeta_45) = 3^36 5^18
known = {3: (2, math.log(3)), 9: (6, 9 * math.log(3)), 5: (4, 3 * math.log(5)), 15: (8, 4 * math.log(3) + 6 * math.log(5)),
         45: (24, 36 * math.log(3) + 18 * math.log(5))}
for m, (ph, ld) in known.items():
    if abs(ph * ell(m) - ld) > 1e-9: bad += 1; print("discriminant formula mismatch", m, ph * ell(m), ld)
for q in [3, 5, 7, 11, 101]:
    for j in [1, 2, 3]:
        for d in [1, 3, 5, 15, 105, 1155]:
            if d % q == 0: continue
            m = q ** j * d
            if ell(m) > j * math.log(q) + (ell(d) if d > 1 else 0.0) + 1e-12: bad += 1; print("ell(q^j d) bound fails", q, j, d)
            if ell(m) > math.log(m): bad += 1
print("(M6) ell(m): violations %d" % bad)
print("RESULT:", "NO VIOLATION" if bad == 0 else "VIOLATIONS: %d" % bad)
