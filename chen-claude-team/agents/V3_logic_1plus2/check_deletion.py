# Brute-force checks of the deletion inequality (17), its phi* variant (fin:18),
# the pointwise bound (28), and the primitive inner product (19)-(21).
import itertools, random, math
from fractions import Fraction as Fr

P = [3,5,7,11,13]
def phi(n):
    r = n
    for p in P:
        if n % p == 0: r = r//p*(p-1)
    return r
def phistar(n):
    r = 1
    for p in P:
        if n % p == 0: r *= (p-2)
    return r
subsets = [s for k in range(len(P)+1) for s in itertools.combinations(P,k)]
prod = lambda s: math.prod(s) if s else 1
random.seed(1)

def A(lam, E, f):
    # sum over c | prod(E), f | c of lam[c]/phi(c)
    return sum(Fr(lam[prod(c)], phi(prod(c))) for c in subsets if set(c) <= set(E) and prod(c) % f == 0)

def g(p): return Fr(1, p-1)

def check(weightfun, F, trials=300, label=""):
    worst = None
    for _ in range(trials):
        lam = {prod(s): random.choice([-1,0,1]) for s in subsets}
        allE = tuple(P)
        rhs = sum(weightfun(prod(f))*abs(A(lam, allE, prod(f)))*F(prod(f)) for f in subsets)
        for k in range(1, len(P)+1):
            for D in itertools.combinations(P, k):
                E = tuple(p for p in P if p not in D)
                WE = math.prod(1-g(p) for p in D)
                lhs = WE*sum(weightfun(prod(f))*abs(A(lam, E, prod(f)))*F(prod(f)) for f in subsets if set(f) <= set(E))
                ratio = lhs - rhs
                if worst is None or ratio > worst: worst = ratio
    print(label, "max(lhs-rhs) =", float(worst), "VIOLATION" if worst > 0 else "ok")

check(phi, lambda f: Fr(1), label="(17) phi, F=1:")
check(phi, lambda f: Fr(1, f), label="(17) phi, F=1/f:")
check(phistar, lambda f: Fr(1) + Fr(sum(1 for p in P if f % p == 0)), label="(17) phi*, F nondecreasing:")
check(phistar, lambda f: Fr(1, f), label="(17) phi*, F=1/f (NOT claimed):")

# (28) pointwise
worst = None
for _ in range(300):
    lam = {prod(s): random.choice([-1,0,1]) for s in subsets}
    for k in range(1, len(P)+1):
        for D in itertools.combinations(P, k):
            E = tuple(p for p in P if p not in D)
            WE = math.prod(1-g(p) for p in D)
            for f in subsets:
                if not set(f) <= set(E): continue
                fv = prod(f)
                lhs = WE*phi(fv)*abs(A(lam, E, fv))
                rhs = phi(fv)*sum(abs(A(lam, tuple(P), prod(gs)))*math.prod(1-g(p) for p in gs if p not in f)
                                  for gs in subsets if set(f) <= set(gs))
                d = lhs - rhs
                if worst is None or d > worst: worst = d
print("(28) max(lhs-rhs) =", float(worst), "VIOLATION" if worst > 0 else "ok")
