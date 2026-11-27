#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
A7_new_routes, Theorem W3 (p + P2 in short windows, bottom of the gap).

Usage:  python -I p2_window.py p2runs_1e12.txt

Input: output of p2runs.exe Y  (histogram of maximal runs of consecutive odd t in [3,Y] with Omega(t)>=3).
For a window of L consecutive even numbers N, N+2, ..., N+2(L-1):
    Bad_L := #{odd t in [3,Y] : t, t+2, ..., t+2(L-1) are all > Y or have Omega >= 3}
           <= sum_r hist[r] * max(0, r-L+1) + final_run
Criterion (RH, Schoenfeld 1976 Cor. 1):  for all even N with 4e18 < N <= Nmax,
    #primes in [N-Y, N-3] >= (Y-2)/log(Nmax) - sqrt(Nmax) log(Nmax)/(4 pi) > Bad_L
    ==> some N+2j (0<=j<=L-1) equals prime + (odd number with Omega<=2).
Decimal arithmetic, 60 digits, outward relative margin 1e-6.
"""
import sys
from decimal import Decimal as D, getcontext

getcontext().prec = 60
PI_LO = D("3.14159265358979323846264338327950288419")


def main():
    path = sys.argv[1]
    hist = {}
    Y = None
    final_run = 0
    selftest = None
    for line in open(path, encoding="utf-8"):
        if line.startswith("# Y ="):
            Y = int(line.split()[3])
            print(line.strip())
        elif line.startswith("# selftest"):
            selftest = int(line.split(":")[1])
            print(line.strip())
        elif line.startswith("# final run"):
            final_run = int(line.split(":")[1])
        elif line.startswith("#") or not line.strip():
            continue
        else:
            r, c = line.split()
            hist[int(r)] = int(c)
    assert Y is not None and selftest == 0
    rmax = max(hist)
    print("longest run of consecutive odd non-P2 numbers in [3,Y]:", rmax, "(count %d)" % hist[rmax])
    if rmax >= 4095:
        print("WARNING: histogram saturated")

    def bad(L):
        return sum(c * (r - L + 1) for r, c in hist.items() if r >= L) + final_run

    def lb(Nmax):
        N = D(Nmax)
        lg = N.ln()
        return D(Y - 2) / lg * (1 - D("1e-6")) - N.sqrt() * lg / (4 * PI_LO) * (1 + D("1e-6"))

    print("\n  L    Bad_L")
    for L in range(1, 41):
        print("  %-3d  %d" % (L, bad(L)))
    print("\n  Nmax       lower bound #primes in [N-Y,N-3]    minimal L")
    for e in ["4.0001e18", "5e18", "7e18", "1e19", "1.5e19", "2e19", "2.5e19", "3e19", "3.5e19", "4e19"]:
        b = lb(e)
        if b <= 0:
            print("  %-9s  (no positive lower bound)" % e)
            continue
        L = 1
        while bad(L) >= b:
            L += 1
        print("  %-9s  %.6e    %d" % (e, b, L))

    # Extension by Dudek-Grenie-Molteni Thm 1.1 (RH): >= sqrt(x) primes in (x-h, x+h),
    # h = (3/2 + 2/log x) sqrt(x) log x, centre x = N-(Y+3)/2 (Y even here -> use x = N - Y/2 - 2, need h <= Y/2 - 2).
    def dgm_ok(Nhigh):
        x = D(Nhigh)
        return (D(3) / 2 * x.ln() + 2) * x.sqrt() * (1 + D("1e-9")) <= D(Y) / 2 - 2
    print("\n  DGM extension: for N in (Nlow, Nhigh], #primes in [N-Y,N-3] >= sqrt(Nlow - Y)")
    for nlow, nhigh in [("2e19", "5e19"), ("2.5e19", "5e19"), ("3e19", "5e19"), ("3.5e19", "5e19")]:
        if not dgm_ok(nhigh):
            print("  (%s, %s]: DGM half-width too large" % (nlow, nhigh))
            continue
        cnt = (D(nlow) - D(Y)).sqrt() * (1 - D("1e-9"))
        L = 1
        while bad(L) >= cnt:
            L += 1
        print("  (%s, %s]: count >= %.6e -> L = %d" % (nlow, nhigh, cnt, L))


if __name__ == "__main__":
    main()
