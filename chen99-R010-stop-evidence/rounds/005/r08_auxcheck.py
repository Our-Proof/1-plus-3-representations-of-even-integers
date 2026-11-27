"""Independent Bonferroni audit and fixed exceptional-prime set refinement."""

from array import array
from bisect import bisect_right
from fractions import Fraction
from itertools import combinations
from math import gcd, prod
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(root / "003"), str(root / "004")]
from r08_p2_fine import SIEVE_LIMIT, dusart_upper, prime_list

H = 399 * 10**16
Z = 50000
LEFT, RIGHT = 4 * 10**18, 401 * 10**16


def pair_table(primes, height=H, cutoff=Z):
    # Independent enumeration of the two bin indices.
    lo, hi = 0, 2_000_000
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 < height:
            lo = mid
        else:
            hi = mid
    assert lo**3 < height <= (lo+1)**3 and lo < SIEVE_LIMIT
    max_a = lo
    u = v = 1
    edges, remaining, mass = [], [], []
    prev = bisect_right(primes, cutoff)
    while cutoff**3 * u < height * v:
        remaining.append(min(max_a, (height*v-1) // (cutoff*cutoff*u)))
        u *= 257
        v *= 256
        right = min((cutoff*u-1)//v, (height-1)//cutoff**2)
        edges.append(min(max_a, right))
        c = max(prev, dusart_upper(right, primes))
        mass.append(c-prev)
        prev = c
    table = {}
    for s in range(len(mass)):
        for j in range(s//2+1):
            a, b = j, s-j
            ways = mass[a]*mass[b] if a!=b else mass[a]*(mass[a]+1)//2
            t = min(edges[a], remaining[s])
            table[t] = table.get(t,0) + ways
    return table


def profiles(primes, boundaries, W, q, lo):
    """Extrema at each cutoff, for each base residue, then globally."""
    classes = [r for r in range(1, q) if gcd(r,q)==1]
    hist = [[0]*q for _ in range(W)]
    global_hist = [0]*q
    maximum = [0]*W
    max_global = 0
    out = [array('I') for _ in range(W+1)]
    idx = bisect_right(primes,Z)
    for t in boundaries:
        while idx < len(primes) and primes[idx]<=t:
            p = primes[idx]; idx += 1
            r,s = p%W,p%q
            hist[r][s] += 1
            global_hist[s] += 1
            maximum[r] = max(maximum[r],hist[r][s])
            max_global = max(max_global,global_hist[s])
        for r in range(1,W):
            out[r].append(min(hist[r][s] for s in classes) if lo else maximum[r])
        out[W].append(min(global_hist[s] for s in classes) if lo else max_global)
    return out


def improved_lower(W, primes):
    from lead_class import integral_floor
    pi0 = Fraction(314159, 100000)
    endpoints = ((2_003_000_000, 42, 43), (142_000_000, 36, 38))
    constant = sum(v*(hi/(8*pi0)+1/(4*pi0)+Fraction(6,lo))
                   for v,lo,hi in endpoints)
    slope = sum(v*(1/(2*pi0)+Fraction(3,lo)) for v,lo,hi in endpoints)
    assert constant < 4_130_000_000 and slope * Fraction(693148, 10**6) < 347_000_000
    J = integral_floor()
    moduli = [q for q in primes if q == W or 41 < q <= Z]
    def leaf(d, phi, lower):
        err = 4_130_000_000 + 347_000_000 * (d-1).bit_length()
        return J//phi-err if lower else (J+phi-1)//phi+err
    def sift(d, phi, end, lower):
        val = leaf(d, phi, lower)
        for j in range(end):
            if lower and val <= 0:
                break
            p = moduli[j]
            nd, nf = d*p, phi*(p-1)
            if not lower and leaf(nd, nf, True) <= 0:
                break
            val -= sift(nd, nf, j, not lower)
        return max(0, val)
    return sift(1, 1, len(moduli), True)


def audit(W, max_q, primes, table):
    edges = sorted(table)
    aux = [p for p in primes if 41<p<=max_q]
    singles = {q:profiles(primes, edges, W, q, True) for q in aux}
    pairs = {(q,r):profiles(primes, edges, W, q*r, False) for q,r in combinations(aux,2)}
    counts = {r:[] for r in range(1,W)}
    for r in counts:
        ps = [p for p in primes if p>Z and p%W==r]
        counts[r] = [bisect_right(ps,e) for e in edges]
    M = prod(p for p in primes if p<=41 and p!=W)
    mlo, mhi = (LEFT+M-1)//M, RIGHT//M
    assert prod(aux[:3]) > mhi
    feasible = [F for n in range(3) for F in combinations(aux,n)
                if (mlo+prod(F)-1)//prod(F)<=mhi//prod(F)]
    feasible_results = {}
    # Each F is the complete set of auxiliary primes dividing this N.
    for F in feasible:
        valid = [q for q in aux if q not in F]
        pairs_used = [p for p in pairs if p[0] in valid and p[1] in valid]
        total = 0
        for i,t in enumerate(edges):
            s = [counts[r][i]-sum(singles[q][r][i] for q in valid) for r in counts]
            p = [sum(pairs[key][r][i] for key in pairs_used) for r in counts]
            joint = sum(pairs[key][W][i] for key in pairs_used)
            a = [min(counts[r][i],v+w) for r,v,w in zip(counts,s,p)]
            num = min(sum(a)-min(a), sum(s)-min(s)+joint)
            total += table[t]*num
        feasible_results[F] = total
    standard = 0
    for i,t in enumerate(edges):
        linear, local = [], []
        for r in counts:
            ss = sorted(singles[q][r][i] for q in aux)
            raw = counts[r][i] - sum(ss[:len(aux)-2])
            linear.append(raw)
            local.append(min(counts[r][i],raw+sum(p[r][i] for p in pairs.values())))
        joint = sum(p[W][i] for p in pairs.values())
        standard += table[t] * min(sum(local)-min(local),sum(linear)-min(linear)+joint)
    count = mhi-mlo+1 - (mhi//W - (mlo-1)//W)
    print("W, maxq, M, index range, number", W, max_q, M, mlo,mhi,count,flush=True)
    print("two-omitted uniform upper",standard,flush=True)
    print("worst exact exception set",max(feasible_results.items(),key=lambda row:row[1]),flush=True)
    print("each feasible exact exception set",feasible_results,flush=True)
    return feasible_results


if __name__=="__main__":
    primes = prime_list(SIEVE_LIMIT)
    table = pair_table(primes)
    print("pair-table edges",len(table),max(table),flush=True)
    for W,max_q in [(7,83),(5,103)]:
        upper = max(audit(W,max_q,primes,table).values())
        lower = improved_lower(W, primes)
        print("sharpened lower, P2 lower", lower, lower-upper, flush=True)
