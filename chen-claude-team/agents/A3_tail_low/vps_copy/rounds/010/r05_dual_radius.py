"""Compare dual collision criterion at three existing Selberg radii."""
from fractions import Fraction as F
from math import prod,isqrt,gcd,ceil
from bisect import bisect_right
from r07_spectral_tail import M,K
LIMIT=4755384658808120;S=10**35

def weights(R):
    spf=list(range(R+1))
    for p in range(2,isqrt(R)+1):
        if spf[p]==p:
            for m in range(p*p,R+1,p):
                if spf[m]==m:spf[m]=p
    den={1:1};ph={1:1};fac={1:()};ds=[1]
    for n in range(2,R+1):
        p=spf[n];d=n//p
        if 17<=p<=5000 and d in den and d%p:
            fac[n]=(p,)+fac[d];den[n]=(p-2)*den[d];ph[n]=(p-1)*ph[d];ds.append(n)
    wt={d:10**12//den[d] for d in ds};G=sum(wt.values());ls={}
    for d in ds:
        v=sum(wt[x] for x in ds[:bisect_right(ds,R//d)] if gcd(d,x)==1)
        lam=(-1)**len(fac[d])*(K*ph[d]*v//(den[d]*G));assert lam
        ls[d]=F(lam,K)
    div={d:[prod(fac[d][j] for j in range(len(fac[d])) if mask>>j&1) for mask in range(1<<len(fac[d]))] for d in ds}
    return ls,ph,fac,div

def moment(ls,ph,fac,div):
    z={}
    for d,l in ls.items():
        v=l*S/ph[d];lo,hi=v.numerator//v.denominator,ceil(v)
        for t in div[d]:
            a,b=z.get(t,(0,0));z[t]=a+lo,b+hi
    a=b=0
    for t,(lo,hi) in z.items():
        mul=prod(p-2 for p in fac[t]);a+=mul*(0 if lo<=0<=hi else min(lo*lo,hi*hi));b+=mul*max(lo*lo,hi*hi)
    return F(a,S*S),F(b,S*S)

for R in (5000,10000,20000):
    ls,ph,fac,div=weights(R);ab={d:abs(l) for d,l in ls.items()}
    I0,I1=moment(ls,ph,fac,div);B0,B1=moment(ab,ph,fac,div)
    margin=F(LIMIT-R,M)-I1;eps=margin/B1
    Z={}
    for d,l in ab.items():
        for t in div[d]:Z[t]=Z.get(t,F(0))+l*ph[d]
    P=sum(prod(F(2-p,p-1) for p in fac[t])*z*z for t,z in Z.items())
    V=sum(ab.values())**2
    random_hi=(P-2*V+B1)/(M*B0)
    print(R,len(ls),'I upper',float(I1),'B upper',float(B1),'dual mean threshold',float(eps*eps),'sampling benchmark upper',float(random_hi),'surplus with eps=1/200',int((margin-B1/200)*M),flush=True)
