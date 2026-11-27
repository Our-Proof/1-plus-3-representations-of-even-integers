# independent check of the size of T+ for the switched upper Rosser sieve at the first cell
import math, sys
from fractions import Fraction
sys.setrecursionlimit(10000)
def primes_upto(n):
    return [p for p in range(3,n+1) if all(p%q for q in range(2,int(p**.5)+1))]
h = 1/16
def cost(p): return math.ceil(math.log(p)/h - 1e-12)
def Tplus(zs_log, cap):
    P = [p for p in primes_upto(int(math.exp(zs_log))+1) if math.log(p) <= zs_log]
    P.sort(reverse=True)
    g = {p: 1.0/(p-1) for p in P}
    V = 1.0
    for p in P: V *= 1-g[p]
    # enumerate upper rule: primes in decreasing order; at odd step test k>3j
    total = 0.0; count = 0
    def rec(i, k, depth, val):
        nonlocal total, count
        total += val; count += 1
        for t in range(i, len(P)):
            p = P[t]; j = cost(p)
            nd = depth+1
            if nd % 2 == 1 and not (k > 3*j):
                continue
            if k - j < 0: continue
            rec(t+1, k-j, nd, -val*g[p])
    rec(0, cap, 0, 1.0)
    return total/V - 1, count, len(P)
for zs_log, theta in [(4.25,0.300),(4.4375,0.315),(4.75,0.3375),(5.0,0.3525)]:
    cap = math.floor(theta*42.83/h)
    T, c, n = Tplus(zs_log, cap)
    print(f"zs_log={zs_log} theta={theta} cap={cap} primes={n} support={c} T+={T:.6f}")
