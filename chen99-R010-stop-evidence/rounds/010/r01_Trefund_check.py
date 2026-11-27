"""Exact small Rosser models check uniform tail refund under arbitrary deletions."""
from fractions import Fraction as F
from itertools import combinations
from math import prod
ps=[3,5,7,11,13,17,19]
def eta(P,D,parity):
    V=prod((F(p-2,p-1) for p in P),start=F(1));M=F(0)
    for n in range(len(P)+1):
        for C in combinations(P,n):
            m=1;ok=True
            for j,p in enumerate(sorted(C,reverse=True),1):
                if j%2==parity and m*p**3>=D:ok=False;break
                m*=p
            if ok:M+=(-1)**n*prod((F(1,p-1) for p in C),start=F(1))
    return abs(M/V-1)
n=0
for t in range(2,len(ps)):
    refund=prod((F(p-2,p-1) for p in ps[t:]),start=F(1));new=ps[:t]
    for D in (100,200,1000,5000,15000,25000,100000,1000000):
        for parity in (0,1):
            old=eta(ps,D,parity)
            for mask in range(1<<t):
                q=[p for j,p in enumerate(new) if mask>>j&1]
                assert eta(q,D,parity)<=refund*old
                n+=1
print(n,'exact mask/level/parity checks passed')
