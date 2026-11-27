"""Classwise Fubini bounds with size-dependent endpoints and a finite sieve on prime shifts."""
from bisect import bisect_right
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import ceil, gcd, isqrt, prod
from pathlib import Path
import json
import sys

from r05_average import A, B, CUT, Q, W, SIEVE_LIMIT, prime_list, tail
sys.path.insert(0,str(Path(__file__).resolve().parents[1] / '007'))
from r02_actual import lower_boxes


@lru_cache(None)
def ceil_root(n,e):
    lo,hi=0,1
    while hi**e<n: hi*=2
    while hi-lo>1:
        mid=(hi+lo)//2
        if mid**e<n: lo=mid
        else: hi=mid
    return hi


@lru_cache(None)
def log_milli(n,up):
    if n==1:return 0
    with localcontext() as ctx:
        ctx.prec=58
        value=1000*Decimal(n).ln()
        return ceil(value.next_plus()) if up else int(value.next_minus())


def upper_bad_prefixes(steps,ps):
    edges=[B*j//steps for j in range(1,steps+1)]
    gross=[sum(nums) for nums in zip(*(tail(ps,CUT,k,edges,256) for k in (3,4,5)))]
    thresholds=[(2*(A-2)*j)//(27*16) for j in range(1,16)]
    small=set(thresholds)|{t for t in edges if t<max(thresholds)}
    lows={t:sum(len(ap)*n for ap,n in lower_boxes(t,CUT,32,ps)) for t in small}
    limited=[n-sum(lows[min(t,e)] for e in thresholds)//16 for t,n in zip(edges,gross)]
    return edges,limited


def conditional_caps(h,X):
    # Weighted counts in a length-h interval, with a positive lower endpoint and top <= X.
    # A prime p <= X contributes log(p)/42.84. All moduli divide 15015.
    sq=ceil_root(X,2); L=log_milli(X,True); pi=Fraction(314159,100000); norm=Fraction(1071,25)
    basic=2*sq/norm*(Fraction(L*L,10**6)/(8*pi)+2)
    slope=2*sq/norm*(Fraction(L,1000)/(2*pi)+2)
    powers=ceil_root(h,2)+1+64*(ceil_root(h,3)+1)
    @lru_cache(None)
    def raw(d):
        phi=prod(p-1 for p in Q if d%p==0)
        error=ceil(basic+slope*Fraction(log_milli(d,True),1000))
        main=Fraction(h,1)/(norm*phi)
        # log(h/d) = log(h) - log(d). Both integer approximants are directed.
        denom=log_milli(h,False)-log_milli(d,True)
        assert denom>0
        bt=ceil(Fraction(2*h*L,denom)/(norm*phi))
        return max(0,int(main)-error-powers),min(ceil(main)+error,bt)
    @lru_cache(None)
    def bounds(d,rest):
        low,high=raw(d)
        if not rest:return low,high
        low=0  # Before accounting for the forbidden classes, only zero is a lower bound.
        for q in rest:
            other=tuple(p for p in rest if p!=q)
            l1,u1=bounds(d,other); l2,u2=bounds(d*q,other)
            low=max(low,l1-u2,(q-2)*l2)
            high=min(high,u1-l2,(q-2)*u2)
        assert 0<=low<=high
        return low,high
    result={}
    for d in range(1,W+1):
        if W%d:continue
        base=d if d%3==0 else 3*d
        result[d]=bounds(base,tuple(p for p in Q if base%p))[1]
    return result


def average(h,edges,mass,minimum):
    left=[0]+edges[:-1]
    caps=[conditional_caps(h,max(CUT+h,B-v)) for v in left]
    failed={}
    for D,l in minimum.items():
        rows=[r[D] for r in caps]
        assert all(a>=b for a,b in zip(rows,rows[1:]))
        budget=sum(m*(a-b) for m,a,b in zip(mass,rows,rows[1:]+[0]))
        failed[D]=budget//l
    def class_sizes(start):
        return {d:sum((start+h-j)//(2*W)-(start-j)//(2*W) for j in range(0,2*W,2) if gcd(j,W)==d) for d in minimum}
    if h==B-A:
        c=class_sizes(A)
        return sum(max(0,n-failed[d]) for d,n in c.items()),failed
    # Move the length-h window through one full CRT period; class counts change by at most one.
    c=class_sizes(0); good=sum(max(0,n-failed[d]) for d,n in c.items()); smallest=good
    for u in range(1,2*W):
        if u%2==0:
            d=gcd(u,W); good-=c[d]>failed[d];c[d]-=1
        if (h+u)%2==0:
            d=gcd(h+u,W);good+=c[d]>=failed[d];c[d]+=1
        smallest=min(smallest,good)
    return smallest,failed

if __name__=='__main__':
    steps=int(sys.argv[1]) if len(sys.argv)>1 else 32
    ps=prime_list(SIEVE_LIMIT)
    minimum={int(d):int(l) for d,l in json.loads(Path(__file__).with_name('r05_lower_masks.json').read_text()).items()}
    edges,mass=upper_bad_prefixes(steps,ps)
    for h in (B-A,10**12,10**11,10**10,10**9,10**8):
        success,failed=average(h,edges,mass,minimum)
        print('h, total available, guaranteed P2, D=1 failure cap:',h,h//2,success,failed[1],flush=True)
