"""Small exact Selberg square upper envelopes, using true finite coefficients."""
from math import isqrt,gcd
from decimal import Decimal as D
from functools import lru_cache
from bisect import bisect_right

RADII=(5,7,10,13,17,23,31,43,59,83,113,157,223,313,443,631,887,1259,1783,2519,3557,5021,7103,10007,14143,20000)

@lru_cache(None)
def base():
    X=max(RADII)
    spf=list(range(X+1))
    for p in range(3,isqrt(X)+1,2):
        if spf[p]!=p:continue
        for j in range(p*p,X+1,2*p):
            if spf[j]==j:spf[j]=p
    den=[0]*(X+1);num=[0]*(X+1);den[1]=num[1]=1
    values=[1];h={1:D(1)};A={1:D(1)};lg={1:D(0)}
    for d in range(3,X+1,2):
        p=spf[d];m=d//p
        if not den[m] or m%p==0:continue
        den[d]=den[m]*(p-2);num[d]=num[m]*(p-1)
        values.append(d);h[d]=D(1)/den[d];A[d]=D(num[d])/den[d];lg[d]=D(d).ln()
    return values,h,A,lg

@lru_cache(None)
def rows(inv):
    values,h,A,lg=base();out=[]
    for R in RADII:
        n=bisect_right(values,R)
        G=sum(h[d] for d in values[:n])-D('1e-30');assert G>0
        a=mom=D(0)
        for d in values[:n]:
            j=bisect_right(values,R//d)
            sub=sum(h[k] for k in values[:j] if gcd(d,k)==1)+D('1e-30')
            l=(A[d]+D('1e-30'))*sub/G
            a+=l;mom+=l*(lg[d]+D('1e-30'))
        a+=D('1e-25');mom+=D('1e-25')
        cap=2*D(R).ln()+D('1e-25')
        C=a*a+D('1e-20')
        f=min(D(1),2*a*mom/(C*cap)+D('1e-25'))
        err=max(D(0),inv/G-1)+D('1e-25')
        out.append((cap,err,C,f))
    return out

if __name__=='__main__':
    from decimal import getcontext
    getcontext().prec=55
    for R,r in zip(RADII,rows(D(20))):print(R,*r,flush=True)
