"""Low-load pruned count for extremely high hit subsets. Exact product cutoff, directed reciprocals."""
from fractions import Fraction as F
from math import isqrt,prod
from bisect import bisect_right
from functools import lru_cache
B=4010000000000000000
P=[p for p in range(17,5001) if all(p%q for q in range(2,isqrt(p)+1))];n=len(P)
Q=10**25;L=[0];U=[0]
for p in P:L.append(L[-1]+Q//p);U.append(U[-1]-(-Q//p))
@lru_cache(None)
def small(i,r):return prod(P[i:i+r]) if i+r<=n else B+1

def count(k,limit=200000):
    calls=0;total=0;amount=0;prefixes=0
    def visit(i,r,d):
        nonlocal calls,total,amount,prefixes
        calls+=1
        if calls>limit:raise RuntimeError('prefix node limit')
        if r==1:
            j=bisect_right(P,B//d)
            if j<=i:return
            prefixes+=1;total+=j-i
            # Sum floor(B/h)+1 over feasible h, upper via reciprocal prefix.
            amount+=-(-B*(U[j]-L[i])//(d*Q))+(j-i)
            return
        for ii in range(i,n-r+1):
            if d*small(ii,r)>B:break
            visit(ii+1,r-1,d*P[ii])
    visit(0,k,1)
    return calls,prefixes,total,amount
if __name__=='__main__':
    for k in (12,11,10,9):
        try:print(k,count(k),flush=True)
        except RuntimeError as e:print(k,str(e),flush=True);break
