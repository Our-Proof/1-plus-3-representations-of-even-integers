#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
A7_new_routes: "prime-ladder window" computations (Theorems W1, W2 of REPORT.md).

Usage (from this directory, standard library only):
    python -I ladder_window.py data_tos/t0.txt.gz

Input: gap-frequency table of T. Oliveira e Silva (https://sweet.ua.pt/tos/gaps.html,
file gaps/t0.txt.gz; "Test interval [2,4d18]", "Double test interval [2,4d17]").
The file is treated as DATA only.

W1 (needs only: max prime gap below 4e18 is 1476; RH via Carneiro-Milinovich-Soundararajan Thm 5):
    largest N1 such that (22/25) sqrt(x) log x <= Y-3 with x = N1 - Y, Y = 4e18-1.
W2 (needs the full frequency table N(g); RH via Schoenfeld 1976 Cor. 1):
    for N <= Nmax, a window of L consecutive even numbers N, N+2, ..., N+2(L-1) contains a
    sum of two odd primes as soon as
        (Y-2)/log(Nmax) - sqrt(Nmax) log(Nmax)/(4 pi)  >  Bad_L,
    Bad_L := sum_{g >= 2L+2} N(g) (g-2L)/2 + 738   (738 = slack for one gap straddling 4e18).
All real arithmetic is done in Decimal with 60 digits and the inequalities are checked with
explicit outward margins (relative 1e-6), far above the rounding error.
"""
import sys, gzip, re
from decimal import Decimal as D, getcontext

getcontext().prec = 60
PI_LO = D("3.14159265358979323846264338327950288419")  # < pi
H = 4 * 10**18
Y = H - 1


def read_table(path):
    freq = {}
    with gzip.open(path, "rt", encoding="utf-8", errors="replace") as f:
        for line in f:
            m = re.match(r"^\s*(\d+)\*?\s+(\S+)\s+(\d+)", line)
            if not m:
                continue
            g = int(m.group(1))
            n = int(m.group(3))
            freq[g] = n
    return freq


def bad(freq, L):
    """upper bound for #{odd t in [3,Y] : t, t+2, ..., t+2(L-1) all composite}"""
    s = 0
    for g, n in freq.items():
        if g >= 2 * L + 2 and g % 2 == 0:
            s += n * ((g - 2 * L) // 2)
    return s + 738


def main_minus_err(Nmax):
    """lower bound (rounded down by 1e-6 relative) for #primes in [N-Y, N-3], all N<=Nmax, N>H+5000"""
    N = D(Nmax)
    lg = N.ln()
    main = D(Y - 2) / lg
    err = N.sqrt() * lg / (4 * PI_LO)
    return (main * (1 - D("1e-6")) - err * (1 + D("1e-6")))


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else "data_tos/t0.txt.gz"
    freq = read_table(path)
    ngaps = sum(freq.values())
    span = sum(g * n for g, n in freq.items())
    gmax = max(g for g, n in freq.items() if n > 0)
    print("rows:", len(freq), " max gap with N(g)>0:", gmax)
    print("sum N(g)   =", ngaps, " (pi(4e18) = 95676260903887607)")
    print("sum g*N(g) =", span, " (should be ~ 4e18)")
    print("mean gap   =", float(span) / ngaps)

    # ---- W1: threshold N1 for the max-gap ladder (window 738 evens) ----
    # condition: (22/25) sqrt(x) log x <= Y - 3, x = N - Y; left side increasing in x.
    def cms_ok(x):
        x = D(x)
        return D(22) / D(25) * x.sqrt() * x.ln() * (1 + D("1e-9")) <= D(Y - 3)
    lo, hi = 10**20, 10**40
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if cms_ok(mid):
            lo = mid
        else:
            hi = mid
    N1 = lo + Y
    print("\nW1: largest x with (22/25)sqrt(x)log(x) <= Y-3 : x = %.6e ; N1 = x+Y = %.6e" % (lo, N1))
    print("    => for every even N with 4e18 < N <= 3.46e33 some N+2j, 0<=j<=737, is a sum of two odd primes [RH]")
    assert cms_ok(D("3.46e33"))

    # ---- W2: frequency-table ladder ----
    print("\nW2: minimal L (number of consecutive even numbers) such that the criterion holds for all N <= Nmax")
    print("    Nmax        primes_lower_bound      L     Bad_L")
    for e in ["4.1e18", "1e19", "1e20", "1e22", "1e24", "1e26", "1e28", "1e29", "1e30", "3e30", "1e31", "3e31", "5e31", "7e31", "8e31"]:
        lb = main_minus_err(D(e))
        if lb <= 0:
            print("    %-10s  no positive lower bound" % e)
            continue
        L = 1
        while bad(freq, L) >= lb:
            L += 1
            if L > 740:
                break
        print("    %-10s  %.6e   %5d   %.6e" % (e, lb, L, bad(freq, L)))
    # ---- W2': Dudek-Grenie-Molteni Thm 1.1 (RH): for x>=2, c = 1/2 + 2/log x, at least sqrt(x) primes
    #      in (x-(c+1)sqrt(x)log x, x+(c+1)sqrt(x)log x).  Centre x = N - (Y+3)/2 (an integer, Y odd),
    #      need half-width h(x) = (3/2 + 2/log x) sqrt(x) log x <= (Y-3)/2, so that the open interval
    #      (x-h, x+h) lies inside [N-Y, N-3].  h(x) is increasing, sqrt(x) is increasing.
    def dgm_ok(x):
        x = D(x)
        return (D(3) / 2 * x.ln() + 2) * x.sqrt() * (1 + D("1e-9")) <= D(Y - 3) / 2
    lo, hi = 10**20, 10**40
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if dgm_ok(mid):
            lo = mid
        else:
            hi = mid
    print("\nW2': DGM range: largest centre x with h(x) <= (Y-3)/2 : x = %.6e  (N = x + (Y+3)/2 = %.6e)" % (lo, lo + (Y + 3) // 2))
    print("     for N in (Nlow, Nhigh] the number of primes in [N-Y,N-3] is >= sqrt(Nlow - (Y+3)/2):")
    for nlow, nhigh in [("3e31", "3.0e32"), ("5e31", "3.0e32"), ("7e31", "3.0e32"), ("8e31", "3.0e32"), ("1e32", "3.0e32"), ("2e32", "3.0e32")]:
        assert dgm_ok(D(nhigh))  # centre x < N <= nhigh
        cnt = ((D(nlow) - D((Y + 3) // 2)).sqrt()) * (1 - D("1e-9"))
        L = 1
        while bad(freq, L) >= cnt:
            L += 1
        print("     (%s, %s]: count >= %.6e  ->  L = %d  (Bad_L = %.6e)" % (nlow, nhigh, cnt, L, bad(freq, L)))
    # a few fixed-L readouts
    print("\n    L      Bad_L")
    for L in (1, 10, 50, 60, 70, 80, 90, 100, 120, 150, 200, 300, 738):
        print("    %-5d  %.6e" % (L, bad(freq, L)))


if __name__ == "__main__":
    main()
