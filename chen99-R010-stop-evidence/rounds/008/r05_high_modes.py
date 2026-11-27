"""Directed Selberg Fourier coefficients and a double large-sieve tail."""
from math import gcd,prod,isqrt
from fractions import Fraction as F
from collections import defaultdict
from itertools import combinations

R=5000; z=3000; W=30030; B=401*10**16; K=10**6; T=10**15


def whole_root(n,d):
    v=isqrt(n//d)
    return v+(v*v*d<n)


def main(z=3000, M=(48087415611985707*33+127)//128, lower=5800448741397768):
    sieve=list(range(R+1))
    for p in range(2,isqrt(R)+1):
        if sieve[p]==p:
            for j in range(p*p,R+1,p):
                if sieve[j]==j:sieve[j]=p
    factors={1:()};ph={1:1};den={1:1}
    for n in range(2,R+1):
        p=sieve[n];m=n//p
        if p<=z and gcd(p,W)==1 and m in factors and m%p:
            factors[n]=(p,)+factors[m];ph[n]=(p-1)*ph[m];den[n]=(p-2)*den[m]
    vals=list(factors); HH={d:10**12//den[d] for d in vals};G=sum(HH.values())
    lam={}
    for d in vals:
        gd=sum(HH[q] for q in vals if q*d<=R and gcd(q,d)==1)
        lam[d]=(-1)**len(factors[d])*(K*ph[d]*gd//(den[d]*G))
    assert lam[1]==K
    low=defaultdict(int); high=defaultdict(int); mainup=0
    for i,d in enumerate(vals):
        for j in range(i+1):
            e=vals[j];g=gcd(d,e);q=d*e//g
            coef=lam[d]*lam[e]*(2 if i!=j else 1)
            if not coef:continue
            phq=ph[d]*ph[e]//ph[g]
            mainup+=-((-coef*T)//(K*K*phq))
            lo=coef*T//(K*K*q);hi=-((-coef*T)//(K*K*q))
            ds=[1]
            for p in (*factors[d],*(p for p in factors[e] if d%p)):
                ds += [p*v for v in ds]
            for h in ds:
                if h>1:
                    low[h]+=lo;high[h]+=hi
    print('first two gamma intervals, units 1e-15',[(p,low[p],high[p]) for p in (17,19)])
    bands={}
    for h in low:
        k=h.bit_length()-1
        val=max(abs(low[h]),abs(high[h]))
        bands[k]=max(bands.get(k,0),val)
    J=10**16//W
    gap=lower-R-M*mainup//T-1
    print('support terms, conductor count, mean multiplier ceiling / 1e15, safe gap',len(vals),len(low),mainup,gap)
    sig=0; restricted=0
    for k in sorted(bands,reverse=True):
        H=2**(k+1);amp=bands[k]
        # sqrt((1+H**2/J)*(B+H**2)*M) bounds block rms before the coefficient.
        sig+=whole_root(amp**2*(J+H**2)*(B+H**2)*M,T*T*J)
        support=min(B+H**2,1485*((B+W-1)//W+H**2))
        restricted+=whole_root(amp**2*(J+H**2)*support*M,T*T*J)
        print('h>=, band coefficient, plain rms, residue-supported rms',2**k,amp,sig,restricted)


if __name__=='__main__':
    import sys
    main(*(int(s) for s in sys.argv[1:]))
