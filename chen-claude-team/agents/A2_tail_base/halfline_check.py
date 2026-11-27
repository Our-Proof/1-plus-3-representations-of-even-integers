"""A2_tail_base: half-line sanity scan for the two Selberg half-line budgets (L>=2100, L>=1900):
main terms recomputed at larger L with frozen exponents; AP by the project's formula; rectangle
cost frozen at its left-end value (project: decreasing).  usage: python halfline_check.py"""
import math
from recompute_selberg import main_terms
T = 1.5e6; U = .74; a, b = .093, .314
def ap2100(L, t):
    A2 = 64207011588780900912692
    return .195 / U * (L**(3 - 3.85) + .082 * A2 / (2 * T) * L**3 * math.exp(-(.5 - t[1]) * L) + .5 * L**(3 - 3.3) * (math.log(b / .217) + 2 / L**2))
def ap1900(L, t, L0=1900):
    A2 = 42903300784599412480693
    rho2CN = (1.637 / 4) * math.exp(L / (1998 * math.log(2000)))
    return (.195 / U * (L**(3 - 3.82) + .082 * A2 / (2 * T) * L**3 * math.exp(-(.5 - t[1]) * L))
            + .195 * 2.17**2 * rho2CN / (2 * U**3 * .087**2) * L * math.exp(-(.5 - t[2]) * L) * (math.log(b / .212) + 2 / L**2))
t2100 = (.45394, .47036, .48795, .47083)
t1900 = (0.449428157975, 0.467547406184, 0.491674377287, 0.468191119305)
for L in (2100, 2200, 2500, 3000, 5000, 1e4, 1e5, 1e7):
    M = main_terms(L, a, b, .217, t2100, 1e-3); ap = ap2100(L, t2100)
    print(f"cfg2100 L={L:g}: M0-M1-M2-M3={M[0]-M[1]-M[2]-M[3]:.6f} AP={ap:.6f} net(rect=.001602)={M[0]-M[1]-M[2]-M[3]-ap-.001602:.6f}")
for L in (1900, 2000, 2100, 2500, 3000, 5000, 1e4, 1e5, 1e7):
    M = main_terms(L, a, b, .212, t1900, 1e-3); ap = ap1900(L, t1900)
    print(f"cfg1900 L={L:g}: M0-M1-M2-M3={M[0]-M[1]-M[2]-M[3]:.6f} AP={ap:.6f} net(rect=.004254)={M[0]-M[1]-M[2]-M[3]-ap-.004254:.6f}")
