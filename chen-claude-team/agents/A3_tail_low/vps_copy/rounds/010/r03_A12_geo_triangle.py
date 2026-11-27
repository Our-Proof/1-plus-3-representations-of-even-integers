"""Extend R's actual short-product geometry without increasing product ceiling."""
from bisect import bisect_right
from math import gcd
from r03_A12_geo_tail import S,B0,W,H,HP,phase_weights,evaluate
lo,hi=5000,30000
c_lo,c_hi=B0[-2:]
lim=(H-5001)//c_hi
assert lim>=450000000
aa=S(lo,hi);raw=[0]*W;NA=0;amin=10**20;amax=0
for i,a in enumerate(aa):
    j=bisect_right(aa,lim//a)
    for b in aa[i+1:j]:
        n=a*b;raw[n%W]+=1;NA+=1
        amin=min(amin,n);amax=max(amax,n)
assert sum(raw)==NA and all(not x or gcd(i,W)==1 for i,x in enumerate(raw))
assert amax*c_hi<=H-5001
LA=amax-amin;LC=c_hi-c_lo-1
print('triangle true products',NA,'min max',amin,amax,'limit',lim,flush=True)
ms=sorted({(Z//h+6)//6 for Z in (LA,LC) for h,_,_ in HP})
out=phase_weights(ms)
# BX reports old c interval; override replaces old disjoint AB rectangle with sorted triangle.
BX=('Rtri',lo,hi,lo,hi,c_lo,c_hi)
result=evaluate(BX,out,(raw,NA,LA,len(aa),len(aa)))
print('triangle exact result',result)
