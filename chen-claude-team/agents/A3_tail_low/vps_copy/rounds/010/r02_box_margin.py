"""True fixed prime boxes, uniform joint marginals up to auxiliary p=5000."""
from collections import Counter
from functools import cache
from math import isqrt
import json,sys
Z=int(sys.argv[1]) if len(sys.argv)>1 else 10**6
hs=list(map(int,sys.argv[2:])) or [53,127,509,997,1999,4999]
comp=bytearray(Z+1)
for p in range(2,isqrt(Z)+1):
    if not comp[p]:comp[p*p::p]=b'\1'*((Z-p*p)//p+1)
A=[n for n in range(5001,Z+1) if not comp[n]]
W=[3,5,7,11,13]
@cache
def collision(d):return sum(v*v for v in Counter(a%d for a in A).values())
for h in hs:
    qs=W+[h];mod=[];phi=[];fac=[];e=[]
    for k in range(64):
        d=f=c=1
        for j,q in enumerate(qs):
            if k>>j&1:d*=q;f*=q-1
            elif j<5:c*=q-2
        mod.append(d);phi.append(f);fac.append(c);e.append(collision(d)*f)
    for j in range(6):
        for k in range(64):
            if k>>j&1:e[k]-=e[k^(1<<j)]
    assert min(e)>=0
    err=sum(e[k]*fac[k] for k in range(1,64));main=1485*len(A)**2;den=phi[-1]
    ordered=max(0,(main-err)//den)
    # ceil(ordered/2) distinct unordered factor pairs, diagonals allowed.
    unordered=(ordered+1)//2
    print(json.dumps(dict(h=h,Z=Z,anchor_population=len(A),main=main,error=err,field=den,unordered=unordered)),flush=True)
