"""Fast independent diagonal evaluation of product-law obstruction, directional integers."""
from fractions import Fraction as F
from math import prod
from functools import cache
from r07_joint_audit import B,M,L,factors
SCALE=10**35;LIMIT=4755384658808120
D=tuple(L)
FS={d:tuple(factors(d)) for d in D}
DIV={d:[prod(FS[d][j] for j in range(len(FS[d])) if mask>>j&1) for mask in range(1<<len(FS[d]))] for d in D}
assert all(t in L for ds in DIV.values() for t in ds)
PRIMES=sorted({p for d in D for p in FS[d]})

def phase(cutoff,alpha):
    rate={p:F(1,p-1) if p<=cutoff else alpha/F(p-1) for p in PRIMES}
    z={}
    for d,lam in L.items():
        if not all(rate[p] for p in FS[d]): continue
        r=lam*prod(rate[p] for p in FS[d])*SCALE
        zl,zh=r.numerator//r.denominator,-(-r.numerator//r.denominator)
        for t in DIV[d]:
            a,b=z.get(t,(0,0));z[t]=a+zl,b+zh
    ll=hh=F(0)
    for t,(a,b) in z.items():
        w=prod(1/rate[p]-1 for p in FS[t])
        aa,bb=a*a,b*b
        ll+=w*(0 if a<=0<=b else min(aa,bb));hh+=w*max(aa,bb)
    return ll*M/SCALE**2,hh*M/SCALE**2

if __name__=='__main__':
    for c in (47,149,239,499,997,1181,2003,5000):
        lo,hi=phase(c,F(0));print('cutoff',c,'lower',lo.numerator//lo.denominator,'upper',-(-hi.numerator//hi.denominator),flush=True)
    x=phase(47,F(0));y=phase(5000,F(0))
    for t in (F(4,5),F(83,100),F(84,100)):
        lo=(1-t)*x[0]+t*y[0];hi=(1-t)*x[1]+t*y[1]
        print('mixture ideal fraction',str(t),'range',lo.numerator//lo.denominator,-(-hi.numerator//hi.denominator),flush=True)
        if t<=F(83,100):assert lo>LIMIT
    # An adjacent pair straddling L, without assuming global monotonicity in cutoff.
    a,b=PRIMES.index(499),PRIMES.index(997)
    while b-a>1:
        i=(a+b)//2;lo,hi=phase(PRIMES[i],F(0))
        assert lo>LIMIT or hi<LIMIT
        if lo>LIMIT:a=i
        else:b=i
    print('adjacent cutoffs, one above and one below L',PRIMES[a],PRIMES[b],flush=True)
    for i in (a,b):
        lo,hi=phase(PRIMES[i],F(0))
        print('near threshold',PRIMES[i],lo.numerator//lo.denominator,-(-hi.numerator//hi.denominator),flush=True)
    for alpha in map(F,['0','1/4','1/2','3/4','4/5','9/10','19/20','1']):
        lo,hi=phase(47,alpha);print('relative hit below all p>47',str(alpha),'range',lo.numerator//lo.denominator,-(-hi.numerator//hi.denominator),flush=True)
