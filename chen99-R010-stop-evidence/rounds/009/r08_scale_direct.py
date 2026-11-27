"""Dimensionless first/second factor grid and rigorous third-prime endpoint pi bounds."""
from decimal import Decimal as D, localcontext
from fractions import Fraction
from math import ceil,isqrt
from pathlib import Path
import sys,json
base=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base/'006'))
from r08_weight import upper_weight

def config(A,B,z,T,astep,bdiv):
    aset=[z]
    while (aset[-1]+1)**3<B:aset.append(aset[-1]+aset[-1]//astep)
    bmax=isqrt((B-1)//(z+1))
    bset=[z]
    for l,h in zip(aset,aset[1:]):
        bset.extend(l+(h-l)*j//bdiv for j in range(1,bdiv+1))
    while bset[-1]<bmax:
        bset.append(min(bmax,bset[-1]+bset[-1]//(astep*bdiv)))
    # The c-query sieve is exact to bmax. Every larger endpoint is located
    # between adjacent knots in the rigorous cumulative prime envelopes.
    cmax=(B-1)//(z+1)**2
    ce=[bmax];cu=[0];cl=[0];d=1024
    while ce[-1]<cmax:
        v=min(cmax,ce[-1]+max(1,ce[-1]//d))
        k=v.bit_length()-1
        a=Fraction(v-2**k,v+2**k)
        part=2*sum(a**j/j for j in (1,3,5,7,9))
        lo=Fraction(693147,10**6)*k+part
        hi=Fraction(693148,10**6)*k+part+2*a**11/(11*(1-a*a))
        ce.append(v);cu.append(int(v/(lo-Fraction(11,10))));cl.append(int(v/(hi-1)))
    with localcontext() as ctx:
        ctx.prec=60
        K=Fraction(ceil(100*(D(B).ln()+D('1e-35'))),100)
    logcuts=[]
    for j in range(1,64):
        if (j*B//64)*(T+2)<2*(A-2):continue
        m=j*B//64
        logcuts.append([str(m),min(10**6,upper_weight(B-m,K))])
    return dict(A=str(A),B=str(B),z=z,T=T,ae=aset,be=bset,ce=ce,cu=cu,cl=cl,logcuts=logcuts)
if __name__=='__main__':print(json.dumps(config(*map(int,sys.argv[1:])),separators=(',',':')))
