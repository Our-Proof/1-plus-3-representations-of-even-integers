#!/usr/bin/env python3
"""Reference magnitudes for REPORT.md (floating point, for orientation only -- not proofs).
Usage: python -I numbers.py"""
import math, sys
sys.stdout.reconfigure(encoding="utf-8")
H = 4e18
print("log(4e18)              =", math.log(H))
print("log(4000000002231369728)=", math.log(4000000002231369728))
for c in (11.97853684902, 13.375, 14, 15.85, 29.28, 32.7):
    print(f"exp({c}) = {math.exp(c):.6g}   (log N at threshold exp(exp({c})))")
print("log(3^145000) =", 145000*math.log(3), " loglog =", math.log(145000*math.log(3)))
print("exp(5.077) =", math.exp(5.077))
# BS v1 parameter slack: alpha*logN - (A+1)*loglogN - u  at N = exp(exp(15.85))
L = math.exp(15.85); alpha = 10**-2.61; u = 10**4.27
for A in (4, 5, 6, 7, 8):
    print(f"BS v1 slack A={A}: alpha*L-(A+1)*loglogN-u = {alpha*L-(A+1)*15.85-u:.1f}")
# heuristic size of the omitted term 12*D_k*sqrt(XY) in BS v1 eq.(dyadic), BJS-style summation:
# per j: 1.1*logD* * 24*D* *sqrt(XY) ~ 13.2*N/log^A N ; number of j: 5 logN/(24 log(1+eps1))
for A, eps1 in ((4, 1e-20), (7, 1e-20), (5, 1e-6)):
    per_j = 13.2 / L**A            # in units of N
    nj = 5*L/(24*math.log1p(eps1))
    total = per_j*nj               # in units of N
    main = 4e-4*2.35/L**2          # 4e-4*U_N*N/log^2 N with U_N>=~2.35 (2e^gamma*C2), units of N
    print(f"A={A}, eps1={eps1:g}: omitted-term total / (4e-4 U_N N/log^2N) ~ {total/main:.3g}")
