"""CRT law with exact first and second hit moments, variable higher hit moments."""
from fractions import Fraction as F
from math import prod
from r07_cap_relaxation import D,FS,DIV,PRIMES,LIMIT,M,L
from functools import cache

def multiply(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c

def coefficients(weights=None):
    # (alpha^omega) Selberg square; exact coefficients in degree 0..6.
    z={d:[F(0)]*5 for d in D}
    for d,lam in (weights or L).items():
        k=len(FS[d]);assert k<5
        a=lam/prod(p-1 for p in FS[d])
        for t in DIV[d]:z[t][k]+=a
    out=[F(0)]*9
    for t,arr in z.items():
        # multiply z_t^2 by prod[(p-1)/alpha - 1].
        k=len(FS[t]);c=[F(1)]
        for p in FS[t]:c=multiply(c,[F(p-1),F(-1)])
        vals=multiply(multiply(arr,arr),c)
        for i,v in enumerate(vals):
            if i<k:assert not v
            elif i-k<len(out):out[i-k]+=v
            else:assert not v
    return out

def e_moments(v):
    E=[F(1),F(0),F(0),F(0)]
    for x in v:
        for i in range(3,0,-1):E[i]+=x*E[i-1]
    return E

def run():
    cs=coefficients()
    print('degree coefficients',[(i,float(v)) for i,v in enumerate(cs)],flush=True)
    xs=[F(1,p-1) for p in PRIMES]
    _,h,e2,e3=e_moments(xs)
    for c in map(F,['3/20','1/5','1/4','1/3','1/2','3/4','9/10']):
        # Set joint triple mass c*x_i*x_j*x_k, pair and single joint moments ideal; higher zero.
        ok=all(1-h+x+c*(e2-x*(h-x))>=0 for x in xs)
        assert c*h<=1
        ok=ok and 1-h+e2-c*e3>=0
        value=M*(sum(cs[:3])+c*cs[3])
        print('triple factor',str(c),'valid',ok,'bill lower',value.numerator//value.denominator,'over L',(value-LIMIT).numerator//(value-LIMIT).denominator,flush=True)
if __name__=='__main__':run()
