"""MV1973 Corollary 1 for bank p>Y and unused artificial small exclusions.
Small finite q sum only, and exact integer outward directions.
"""
from math import isqrt,gcd,prod
from functools import cache
from fractions import Fraction as F
from r05_bank_independent import X,Y,CAP,S,LEVEL,E,leaf,walk,th
SCALE=10**24;LOGXNUM=25329;LOGXDEN=1000
# log X=11log10<25.329 from elementary certified rational interval (audit below).
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'009'))
from r02_largec import log_bounds
assert log_bounds(X)[1]<F(LOGXNUM,LOGXDEN)
assert log_bounds(Y)[1]<12
ZTOP=2*isqrt((X+LEVEL)//(LEVEL+1))+3
PS=[];fac=[()]*(ZTOP+1);sf=[True]*(ZTOP+1)
for q in range(2,ZTOP+1):
    if not fac[q]:
        PS.append(q)
        for i in range(q,ZTOP+1,q):fac[i]+=q,
        for i in range(q*q,ZTOP+1,q*q):sf[i]=False
Q=[q for q in range(1,ZTOP+1) if sf[q]]

def ceilq(a,b):return -(-a//b)

@cache
def mv(n,d,k):
    # `n` is an arbitrary interval length cap in the AP index; hence extend
    # to n consecutive integers.  All actual p>Y>z, gcd(d,p)=1.
    # ω(q)=2 at each unused small wheel prime not dividing d, 1 otherwise.
    possible=n//2+(n%2) if d%2 else n
    if n<=5:return possible,0
    small=set(S[:k]);rt=isqrt(n)
    zs=sorted(set(max(1,z) for z in (rt//3,rt//2,2*rt//3,rt,4*rt//3,2*rt)))
    best=possible;bestz=0
    for z in zs:
        assert z<=ZTOP and z<Y
        lower=0
        for q in Q:
            if q>z:break
            if gcd(q,d)!=1:continue
            num=den=1
            for p in fac[q]:
                om=2 if p in small else 1
                assert om<p
                num*=om;den*=p-om
            lower+=(2*SCALE*num)//(den*(2*n+3*q*z))
        assert lower>0
        bound=SCALE//lower
        if bound<best:best,bestz=bound,z
    return best,bestz

@cache
def new(d,phi,k):
    if d>LEVEL:
        n=ceilq(X,d);count,z=mv(n,d,k);u=ceilq(LOGXNUM*count,LOGXDEN)
        return 0,min(leaf(d,phi)[1],u)
    # For p>Y the BMOR downward correction need only count p≤Y in that class.
    lo,hi=leaf(d,phi);lo=max(0,lo-12*ceilq(Y,d))
    if k==0:return lo,hi
    r=S[k-1]
    a,b=new(d,phi,k-1);c,e=new(d*r,phi*(r-1),k-1)
    return max(0,a-e),b-c

if __name__=='__main__':
    print('MV root restricted bank',new(1,1,len(S)),'original root',walk(1,1,S)[0]-26*Y)
    for d,k in ((31*29*23*19,6),(31**4,9),(149**3,9),(997**2,9),(65537*29,8),(65537**2,9)):
        n=ceilq(X,d);count,z=mv(n,d,k);p=prod((r-1) for r in set(fac[d]) if r) if d<=ZTOP else 0
        print('leaf d,k,n',d,k,n,'MV cap primes',count,'z',z,'theta cap',ceilq(LOGXNUM*count,LOGXDEN))
    for r in (31,149,997,65537):
        t0=t1=rep0=rep1=0;d=r
        rate=min(th,64*17-(r**64).bit_length()+1)
        while d<=CAP:
            phi=d-d//r;ov=walk(d,phi,S)[1];nv=min(ov,new(d,phi,len(S))[1]);
            t0+=rate*ov;t1+=rate*nv
            if d!=r:rep0+=rate*ov;rep1+=rate*nv
            print('group power',r,d,'theta upper old vs new',ov,nv,'saved',ov-nv)
            d*=r
        print('GROUP MV',r,t0,t1,'saved',t0-t1,'repeated old new',rep0,rep1)
