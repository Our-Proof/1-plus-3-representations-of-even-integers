"""A2_tail_base: independent recomputation of the normalised Chen budget
   C(N)/Theta >= M0 - M1 - M2 [- M3] - AP - rect - reserve
for the VPS99 base-segment endpoints L0 = 30000, 4600, 3000 (three-part Rosser/BJS sieve).
Formulas were re-derived by the auditor (see REPORT.md section 2); quadrature is
Gauss-Legendre in float64 (not interval arithmetic; accuracy ~1e-12, margins are >=3e-3).
usage: python recompute_base.py
"""
import math
from functools import lru_cache

EG = math.exp(0.5772156649015329)          # e^gamma

def gl(n):
    xs, ws = [], []
    for i in range(1, n + 1):
        x = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-16:
                break
        xs.append(x); ws.append(2 / ((1 - x * x) * dp * dp))
    return xs, ws
XS, WS = gl(24)

def quad(fun, a, b, pieces=1):
    tot = 0.0
    h = (b - a) / pieces
    for j in range(pieces):
        lo = a + j * h; mid = lo + h / 2
        tot += sum(w * fun(mid + x * h / 2) for x, w in zip(XS, WS)) * h / 2
    return tot

# linear sieve functions F, f (beta = 2), by the delay equations (sF)'=f(s-1), (sf)'=F(s-1)
@lru_cache(maxsize=None)
def sF(s):
    if s <= 3: return 2 * EG
    if s <= 5: return 2 * EG + quad(lambda t: f(t - 1), 3, s)
    if s <= 7: return sF(5.0) + quad(lambda t: f(t - 1), 5, s)
    raise ValueError
@lru_cache(maxsize=None)
def sf(s):
    if s <= 2: return 0.0
    if s <= 4: return 2 * EG * math.log(s - 1)
    if s <= 6: return sf(4.0) + quad(lambda t: F(t - 1), 4, s)
    raise ValueError
def F(s): return sF(s) / s
def f(s): return sf(s) / s
def e2h(s):
    if s <= 2: return 1.0
    if s <= 3: return math.exp(2 - s)
    return 3 * math.exp(2 - s) / s

def qG(L):   # BS (arXiv:2211.08844v1) Lemma 3 with X2 = N, positive terms only
    return 0.165 + 12.683 / L + 254.980 / L**2 + 2607.854 / L**3 + 11605.056 / L**4

def budget(name, L, a, b, t, eta, eps, delta, beta, T, u16, kappa, R0exp, apcoef, two_regions=False, A2=None, verbose=True):
    """t=(t1,t2,t3); eta=((eta1+,eta1-),eta2+,eta3+); beta=(b1,b2,b3)."""
    v = 1e-10; U = 0.74
    C1, C2 = 106, 108
    t1, t2, t3 = t
    (e1p, e1m), e2p, e3p = eta
    s1 = t1 / a
    l = f(s1) - C2 * eps * e2h(s1); w = F(s1) + C1 * eps * e2h(s1)
    M0 = (1 - v) / a * ((1 + e1p) * l - (e1p + e1m) * w)
    # M1: half weight, sum over z<=q<y
    kern = lambda uu: (F((t2 - uu) / a) + C1 * eps * e2h((t2 - uu) / a)) / uu
    brk = sorted(x for x in {t2 - 2 * a, t2 - 3 * a, t2 - 4 * a} if a < x < b)
    pts = [a] + brk + [b]
    I1 = sum(quad(kern, pts[i], pts[i + 1], 8) for i in range(len(pts) - 1))
    Fstar = F((t2 - b) / a) + C1 * eps
    M1 = (1 + e2p) * (1 + 2 / L) * (1 + v) / (2 * a) / (1 - math.exp(-a * L)) * (I1 + 2 * Fstar / L**2)
    ell = math.log1p(delta)
    pref = (1 + e3p) * (1 + v) * (2 * EG / t3 + C1 * eps / b) * (1 + delta) * (1 + 4 / L)
    if not two_regions:
        K = quad(lambda x: math.log(2 - 3 * x) / (x * (1 - x)), a, b, 16)
        M2 = pref / 2 * (K + 2 / L**2 + (math.log(b / a) + 2 / L**2) * (6 * ell / L + 8 / L**2)); M3 = 0.0
    else:
        K1 = quad(lambda x: math.log((1 - x - b) / b) / (x * (1 - x)), a, b, 16)
        K2 = quad(lambda x: math.log((1 - 2 * x) / x) / (x * (1 - x)), b, 1 / 3, 16)
        M2 = pref / 2 * (K1 + 2 / L**2 + (math.log(b / a) + 2 / L**2) * (24 * ell / L + 8 / L**2))
        M3 = pref * (K2 + 2 / L**2 + (math.log(1 / (3 * b)) + 2 / L**2) * (24 * ell / L + 8 / L**2))
    # ordinary AP cost (all integer moduli below H_i), pointwise coefficient apcoef
    if A2 is None:
        AP = apcoef * (L**(3 - beta[0]) + 0.5 * L**(3 - beta[1])) / U
    else:
        AP = apcoef / U * L**(3 - beta[0]) + apcoef * 0.082 * A2 / (2 * U * T) * L**3 * math.exp(-(0.5 - t2) * L)
    rect = 36 * math.sqrt(1 + delta) / (U * ell) * L**(3 - beta[2]) + 13 * (1 + delta) * L**5 * math.exp(-a * L * R0exp) / (U * ell)
    net = M0 - M1 - M2 - M3 - AP - rect - 3e-7
    cost = [math.log(kappa) + (u16[i] / 16) * math.log(T) for i in range(3)]
    slack = [(0.5 - t[i]) * L - beta[i] * math.log(L) - cost[i] for i in range(3)]
    if verbose:
        print(f"== {name}: L={L}  s1={s1:.4f}  s_q in [{(t2-b)/a:.4f},{(t2-a)/a:.4f}]  s3={t3/b:.4f}")
        print(f"   M0={M0:.8f}  M1={M1:.8f}  M2={M2:.8f}  M3={M3:.8f}")
        print(f"   AP={AP:.8f}  rect={rect:.3e}   qG(L)+1/(16pi)={qG(L)+1/(16*math.pi):.6f} (coef used {apcoef})")
        print(f"   NET = {net:.8f}    support slacks = {[round(x,5) for x in slack]}")
    return net

if __name__ == '__main__':
    e87 = 0.000392
    # 30000:  z=N^(1/8), y=N^(1/3), T=5e6, u=87/16 for all three, support cost log(165/169)+u log T
    budget("L0=30000", 30000, 1/8, 1/3, (.496, .496, .49475), ((e87, e87), e87, e87), 1/41219, 1e-8,
           (3.5, 3.5, 7), 5e6, (87, 87, 87), 165/169, 1/12, 0.186)
    for L in (30000, 40000, 1e5, 1e6, 1e8):
        n = budget("", L, 1/8, 1/3, (.496, .496, .49475), ((e87, e87), e87, e87), 1/41219, 1e-8,
               (3.5, 3.5, 7), 5e6, (87, 87, 87), 165/169, 1/12, 0.186, verbose=False)
        print(f"   half-line check L={L:g}: net={n:.8f}")
    # 4600:  z=N^.089, support cost log(165/169)+(71/16) log T  (large-prime prefix saves one factor T)
    budget("L0=4600", 4600, .089, 1/3, (.4786, .4786, .474), ((e87, e87), e87, e87), 1/41219, 1e-4,
           (3.5, 3.5, 6), 5e6, (71, 71, 71), 165/169, 1/6, 0.195)
    for L in (4600, 5000, 1e4, 3e4, 1e6):
        n = budget("", L, .089, 1/3, (.4786, .4786, .474), ((e87, e87), e87, e87), 1/41219, 1e-4,
               (3.5, 3.5, 6), 5e6, (71, 71, 71), 165/169, 1/6, 0.195, verbose=False)
        print(f"   half-line check L={L:g}: net={n:.8f}")
    # 3000:  z=N^.093, y=N^.304, T=1.5e6 from p=3, depths 94/16,72/16,78/16, support cost log(3/25)+(u-1) log T
    D58 = 2.0**58
    eta3000 = ((33467983575835 / D58, 33133577174148 / D58), 1451170582902130 / D58, 538539782748017 / D58)
    A2 = 41966055277653217402549
    budget("L0=3000 (rect term NOT comparable: project uses a different BT/large-sieve bound)", 3000, .093, .304,
           (.5 - .0321, .5 - .0213, .5 - .0284), eta3000, .000047127, 1e-3,
           (3.6, 2, 4), 1.5e6, (78, 56, 62), 3 / 25, 1/6, 0.195, two_regions=True, A2=A2)
    print("   F(87/16)-1 = %.6e, 1-f(87/16) = %.6e  (continuous limits of eta+-, T=5e6 certificate: 3.914e-4)" % (F(87/16) - 1, 1 - f(87/16)))
    print("   ideal Chen margin, level 1/2, z=N^(1/8), y=N^(1/3): %.6f" % (8 * f(4.0) - 4 * EG / 2 * math.log(6) * 1 - EG * 2 * quad(lambda x: math.log(2 - 3 * x) / (x * (1 - x)), 1/8, 1/3, 16)))
