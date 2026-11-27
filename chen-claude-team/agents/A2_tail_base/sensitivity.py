"""A2_tail_base: sensitivity of the closed-segment budgets to the Selberg constant-term gain
G_2(R) >= A(log R + 1.26), and a check of sum |b(n)| n^(1/4) < 10 used for |G_2(v)-A(log v+gamma+log 2)| <= 20 v^(-1/4).
usage: python sensitivity.py"""
import math
from recompute_selberg import main_terms
T = 1.5e6
def ts(L0, beta):
    cost = [math.log(3 / 25) + (94 / 16 - 1) * math.log(T), math.log(3 / 25) + (72 / 16 - 1) * math.log(T), 0.0, 0.0]
    return tuple(.5 - (cost[i] + beta[i] * math.log(L0) + .04) / L0 for i in range(4))
rho = 1001 / 1002
cases = [
 ("[2000,2100]", 2000, 2100, .217, (.45173, .46892, .48743, .46957), .00725832 + .001602, dict(Alo=1 + 1 / 2100 - 1e-10, Ahi=1 + 1 / 2000 + 4 / 2000**2)),
 ("[1800,1900]", 1800, 1900, .212, ts(1800, (3.82, 1.85, 2.09, 8)), .00973612 + .005173, dict(Alo=1 + 1 / 1900 - 1e-10, Ahi=1 + 1 / 1800 + 4 / 1800**2)),
 ("[1600,1800]", 1600, 1800, .212, (.443676, .464935, .493612, .463086), .00214069676 + .00863755617 + .0000366385, dict(Alo=rho, Ahi=rho)),
 ("[1500,1600]", 1500, 1600, .212, (.44005468264, .46264651830, .49324517057, .46925780770), .00211141225 + .00944214449 + .00417981421, dict(Alo=rho, Ahi=rho)),
]
print("segment      net(no gain)   net(gain 1.26/L1)   [AP+rect quoted from project]")
for name, L0, L1, c, t, costs, kw in cases:
    out = []
    for g in (0.0, 1.26 / L1):
        M = main_terms(L0, .093, .314, c, t, 1e-3, gainS=g, gainT=2 * g, **kw)
        out.append(M[0] - M[1] - M[2] - M[3] - costs - 1e-6)
    print(f"{name:12s} {out[0]:+.6f}      {out[1]:+.6f}")
# Euler product for sum |b(n)| n^(1/4):  b(2)=-1/2, b(p)=2/(p(p-2)), b(p^2)=-1/(p(p-2))
def primes(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n**.5) + 1):
        if s[i]: s[i * i::i] = bytes(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]
P = primes(10**7)
prod = 1 + .5 * 2**.25
for p in P[1:]:
    prod *= 1 + 2 * p**.25 / (p * (p - 2)) + p**.5 / (p * (p - 2))
tail = sum(2.0 * n**-1.75 + n**-1.5 for n in ()) # tail beyond 1e7: < int (2x^-1.75+x^-1.5)(1+3/x) dx
tail = (2 / .75 * 1e7**-.75 + 2 * 1e7**-.5) * 1.000001
print(f"prod_(p<=1e7) (1+|b(p)|p^(1/4)+|b(p^2)|p^(1/2)) = {prod:.6f};  log-tail < {tail:.2e}  => total < {prod*math.exp(tail):.6f}  (needs < 10)")
print("gamma+log2 - 20 e^(-10)/A =", 0.5772156649 + math.log(2) - 20 * math.exp(-10) / 0.75739, " (needs > 1.26, uses log R >= 40)")
