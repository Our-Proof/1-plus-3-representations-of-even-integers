"""Replay the triple bound of r07, using independent pair and histogram counts."""

from bisect import bisect_right
from itertools import combinations
from math import comb, prod
from pathlib import Path
import sys

base = Path(__file__).resolve().parents[1]
sys.path[:0]=[str(base/'005'),str(base/'004'),str(base/'003')]
from r08_auxcheck import pair_table
from r08_grid import prime_list

A, B, Z = 4*10**18, 401*10**16, 40000
AUX = (29,31,37,41,43,47,53,59,61,67,71,73,79,83,89)
LOWER = (10794,12077,12015,11870,11795,11762,11705,11633,11575,11558,11511,11483,11470,11433,11411,11380)


def extrema(ps, edges, width, lower):
    counts = [0]*width
    pos = bisect_right(ps,Z)
    last = 0
    result = []
    for t in edges:
        while ps[pos]<=t:
            a=ps[pos]
            pos+=1
            counts[a%width]+=1
            if not lower:
                last=max(last,counts[a%width])
        if lower:
            last=min(counts[1:])  # used only for prime widths
        result.append(last)
    return result


def four(primes, d=256, prune=True):
    # All four prime factors are < B/Z**3 < 63,000; no asymptotic pi inputs.
    lo = bisect_right(primes,Z)
    u=v=1
    bins=[]
    while Z**4*u < B*v:
        u*=d+1
        v*=d
        right=(Z*u-1)//v
        hi=bisect_right(primes,min(right,(B-1)//Z**3) if prune else right)
        bins.append(hi-lo)
        lo=hi
    J=len(bins)-1
    counts=[[0]*(J+1) for _ in range(5)]
    counts[0][0]=1
    for j,c in enumerate(bins):
        if c:
            for n in range(4,0,-1):
                for take in range(1,n+1):
                    shift=j*take
                    choices=comb(c+take-1,take)
                    for cost in range(J-shift+1):
                        counts[n][cost+shift]+=choices*counts[n-take][cost]
    return sum(counts[4])


def main():
    ps=prime_list(2_000_000)
    z=int(sys.argv[2]) if len(sys.argv)>2 and sys.argv[1]=="--edges" else Z
    table=pair_table(ps,B,z)
    grid=sorted(table)
    if sys.argv[1:2]==["--edges"]:
        import json
        print(json.dumps([[t,str(table[t])] for t in grid],separators=(",",":")))
        return
    weight=[table[e] for e in grid]
    def integrate(profile):
        return sum(a*b for a,b in zip(weight,profile))
    whole=integrate([bisect_right(ps,t)-bisect_right(ps,Z) for t in grid])
    single={q:integrate(extrema(ps,grid,q,True)) for q in AUX}
    joint={(q,r):integrate(extrema(ps,grid,q*r,False)) for q,r in combinations(AUX,2)}
    b4=four(ps)
    assert b4==21416841962 and four(ps,prune=False)==21416854202
    p23=prod(q for q in ps if q<=23)
    margins=[]
    for k in range(len(AUX)+1):
        for F in combinations(AUX,k):
            M=p23*prod(F)
            if M>B: continue
            good=[q for q in AUX if q not in F]
            b3=whole-sum(single[q] for q in good)+sum(joint[q,r] for q,r in combinations(good,2))
            l=max([LOWER[0]]+[LOWER[AUX.index(q)+1] for q in F])*10**12
            margins.append((l-b3-b4,F,l,b3))
    ans=min(margins)
    print("edges, whole, four, masks",len(grid),whole,b4,len(margins))
    print("min margin, divisors, lower, triple",ans)
    print("number of 23# multiples", B//p23-(A-1)//p23)
    assert ans==(100910656438684,(),10794000000000000,10693067926719354)


if __name__=='__main__':
    main()
