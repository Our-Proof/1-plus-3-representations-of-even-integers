"""Exact toy audit of adaptive first-failure orientation, repeated tags and terminal cost."""
from fractions import Fraction as F
from itertools import combinations
from math import prod

P=[7,11,13,17,19,23]
tag={7:2,11:2,13:3,17:3,19:4,23:4}
g=lambda p:F(1,p-1)
top=11
V=prod(1-g(p) for p in P)

def check(upper,initial):
    price=lambda B,par:F(1+B+(3 if upper!=bool(par) else 0),100)
    W=[[price(B,par) for B in range(top+1)] for par in (0,1)]
    decisions={}
    for k in (2,3,4):
        block=[p for p in P if tag[p]==k]
        M=sum(g(p) for p in block)
        fail=prod(1-g(p) for p in P if tag[p]<k)/V
        for B in range(top,-1,-1):
            for parity in (0,1):
                nxt=B+k;ch=(1-parity)==int(upper)
                if ch:
                    stop=nxt+k>top or fail<=W[1-parity][nxt]
                    decisions[B,parity,k]=stop
                    take=fail if stop else W[1-parity][nxt]
                elif nxt<=top:take=W[1-parity][nxt]
                else:continue
                W[parity][B]+=M*take
    kept=[];failed=[]
    def visit(prefix,B,below):
        kept.append((prefix,B))
        parity=len(prefix)%2
        for p in reversed(P):
            if p>=below:continue
            k=tag[p]
            if decisions.get((B,parity,k),False):failed.append(prefix+(p,))
            else:
                assert B+k<=top
                visit(prefix+(p,),B+k,p)
    visit((),initial,100)
    for r in range(len(P)+1):
        for subset in combinations(P,r):
            value=sum((-1)**len(d) for d,_ in kept if set(d)<=set(subset))
            assert value>=int(not subset) if upper else value<=int(not subset)
    weight=lambda d:prod(map(g,d))
    envelope=sum((-1)**len(d)*weight(d) for d,_ in kept)
    f=sum(weight(d)*prod(1-g(p) for p in P if p<d[-1]) for d in failed)
    assert (envelope-V if upper else V-envelope)==f
    exact=f/V+sum(weight(d)*price(B,len(d)%2) for d,B in kept)
    assert exact<=W[0][initial]
    return len(kept),len(failed),exact,W[0][initial]
if __name__=='__main__':
    for args in ((False,0),(True,2),(True,4)):
        print(*args,*check(*args))
