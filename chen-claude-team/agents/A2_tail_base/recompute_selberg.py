"""A2_tail_base: independent recomputation of the main terms of the VPS99 'mixed Selberg' budgets
(L>=2100, [2000,2100], L>=1900, [1800,1900]).  Remainder terms (AP, weighted rectangles) are taken
from the project's own stated bounds; only main terms M0..M3 and the AP formula are recomputed here.
usage: python recompute_selberg.py"""
import math
from recompute_base import F, f, e2h, quad, EG
D58 = 2.0**58
ETA94 = (33467983575835 / D58, 33133577174148 / D58); ETA72 = 1451170582902130 / D58
EPS = .000047127; T = 1.5e6; U = .74

def main_terms(L, a, b, c, t, delta, gainS=0.0, gainT=0.0, Alo=1.0, Ahi=None):
    t1, t2, ts, t3 = t; v = 1e-10
    if Ahi is None: Ahi = 1 + 2 / L
    s1 = t1 / a
    M0 = Alo * (1 - v) / a * ((1 + ETA94[0]) * (f(s1) - 108 * EPS * e2h(s1)) - sum(ETA94) * (F(s1) + 106 * EPS * e2h(s1)))
    kern = lambda u: (F((t2 - u) / a) + 106 * EPS * e2h((t2 - u) / a)) / u
    brk = sorted(x for x in {t2 - 2 * a, t2 - 3 * a, t2 - 4 * a} if a < x < c)
    pts = [a] + brk + [c]
    I_small = sum(quad(kern, pts[i], pts[i + 1], 8) for i in range(len(pts) - 1))
    M1a = (1 + ETA72) * Ahi * (1 + v) / (2 * a) * (I_small + 2 * (F((t2 - c) / a) + 106 * EPS) / L**2)
    wmax = (ts - c) / 2
    def den(u):
        w = (ts - u) / 2
        loss = ((w + 5 / L) * math.log(w / a) - (w - a) if w > a else 0.0) + (max(wmax - a, 0) + 5 / L) / (a * L)**2
        return w + gainS - (1 + 1e-12) * loss
    ustar = ts - 2 * a
    pts = [c] + ([ustar] if c < ustar < b else []) + [b]
    I_large = sum(quad(lambda u: EG / den(u) / u, pts[i], pts[i + 1], 8) for i in range(len(pts) - 1))
    M1b = Ahi * (1 + v) / 2 * (I_large + 2 * EG / den(b) / L**2)
    ell = math.log1p(delta)
    pref = (1 + v) * (2 * EG / (t3 + gainT)) * (1 + delta) * (1 + 4 / L)
    K1 = quad(lambda x: math.log((1 - x - b) / b) / (x * (1 - x)), a, b, 16)
    K2 = quad(lambda x: math.log((1 - 2 * x) / x) / (x * (1 - x)), b, 1 / 3, 16)
    M2 = pref / 2 * (K1 + 2 / L**2 + (math.log(b / a) + 2 / L**2) * (24 * ell / L + 8 / L**2))
    M3 = pref * (K2 + 2 / L**2 + (math.log(1 / (3 * b)) + 2 / L**2) * (24 * ell / L + 8 / L**2))
    return M0, M1a + M1b, M2, M3

def show(name, L, a, b, c, t, delta, AP, rect, claim, **kw):
    M0, M1, M2, M3 = main_terms(L, a, b, c, t, delta, **kw)
    net = M0 - M1 - M2 - M3 - AP - rect - 1e-6
    print(f"== {name}\n   mine : M0={M0:.8f} M1={M1:.8f} M2={M2:.8f} M3={M3:.8f}  (AP={AP:.8f}, rect={rect:.6f} as stated by project)  NET={net:.8f}")
    print(f"   VPS99: M0>{claim[0]} M1<{claim[1]} M2<{claim[2]} M3<{claim[3]}  net>{claim[4]}")

if __name__ == '__main__':
    a, b = .093, .314
    # L >= 2100  (r06-regions.md table, r10: net > .01470559)
    L = 2100; A2 = 64207011588780900912692; t = (.45394, .47036, .48795, .47083)
    AP = .195 / U * (L**(3 - 3.85) + .082 * A2 / (2 * T) * L**3 * math.exp(-(.5 - t[1]) * L) + .5 * L**(3 - 3.3) * (math.log(b / .217) + 2 / L**2))
    show("L>=2100 (evaluated at 2100)", L, a, b, .217, t, 1e-3, AP, .001602, (10.72340407, 8.05455484, 2.58489611, .05759777, .01470559))
    # [2000,2100]: fixed gains 1.26/2100 (Selberg A_q) and 2.52/2100 (switch), |A| in [1+1/2100-1e-10, 1+1/2000+4/2000^2]
    L = 2000; t = (.45173, .46892, .48743, .46957)
    AP = .195 / U * (L**(3 - 3.85) + .041 * A2 / (2 * T) * L**3 * math.exp(-(.5 - t[1]) * L) + .5 * L**(3 - 3.3) * (math.log(b / .217) + 2 / L**2))
    show("[2000,2100] (evaluated at 2000)", L, a, b, .217, t, 1e-3, AP, .001602, (10.72684317, 8.05386576, 2.58547497, .05761128, .02026137),
         gainS=1.26 / 2100, gainT=2.52 / 2100, Alo=1 + 1 / 2100 - 1e-10, Ahi=1 + 1 / 2000 + 4 / 2000**2)
    # L >= 1900 (r03-selberg.md): c=.212, beta=(3.82,1.85,2.09,8), slack .04
    for L0, claim, rect, gain in ((1900, (10.71977704, 8.03777079, 2.59999348, .05793550, .00795137), .00425399, 0.0),
                                  (1800, (10.72301575, 8.03592591, 2.60141590, .05796801, .01212612), .00517243, 1.26 / 1900)):
        c = .212; beta = (3.82, 1.85, 2.09, 8)
        cost = [math.log(3 / 25) + (94 / 16 - 1) * math.log(T), math.log(3 / 25) + (72 / 16 - 1) * math.log(T), 0.0, 0.0]
        t = tuple(.5 - (cost[i] + beta[i] * math.log(L0) + .04) / L0 for i in range(4))
        print("   t_i =", [round(x, 12) for x in t])
        A2 = 42903300784599412480693
        rho2CN = .47
        d0 = .082 if L0 == 1900 else .041
        AP_old = .195 / U * (L0**(3 - beta[0]) + d0 * A2 / (2 * T) * L0**3 * math.exp(-(.5 - t[1]) * L0))
        AP_sel = .195 * 2.17**2 * rho2CN / (2 * U**3 * .087**2) * L0 * math.exp(-(.5 - t[2]) * L0) * (math.log(b / c) + 2 / L0**2)
        kw = {} if gain == 0 else dict(gainS=gain, gainT=2 * gain, Alo=1 + 1 / 1900 - 1e-10, Ahi=1 + 1 / L0 + 4 / L0**2)
        show(f"L0={L0}", L0, a, b, c, t, 1e-3, AP_old + AP_sel, rect, claim, **kw)
        print(f"   AP_old={AP_old:.8f} AP_selberg={AP_sel:.8f}")
