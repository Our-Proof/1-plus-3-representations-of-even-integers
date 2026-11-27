"""The reduced counting function, exact through its maximum-discrepancy residue."""
from decimal import Decimal as D, getcontext
from functools import cache
from math import gcd,prod
getcontext().prec=48
PS=(2,3,5,7,11,13)
PAD=D('1e-27')

@cache
def majorant(last,periods,merged_colours=False):
    ps=[p for p in PS if p<=last]; mod=prod(ps); phi=prod(p-1 for p in ps)
    coprime=[i for i in range(1,mod+1) if gcd(i,mod)==1]
    peak,at=max((j*mod-phi*i,i) for j,i in enumerate(coprime,1))
    M=at+periods*mod
    A=periods*phi+sum(i<=at for i in coprime)
    rho=D(phi)/mod
    H=logH=D(0)
    for r in range(periods+1):
        for i in coprime:
            n=r*mod+i
            if n>M:break
            H+=D(1)/n
            logH+=D(n).ln()/n
    ds=[(1,1)]
    for p in ps[1:]:
        colour=D(3)-1/D(p-2) if merged_colours else D(3)
        ds += [(g*p,colour*c) for g,c in ds]
    return M,rho,H,logH,A,ds

def ratios(last,periods,v,merged_colours=False):
    v=D(v);M,rho,H,logH,A,ds=majorant(last,periods,merged_colours)
    assert D(ds[-1][0]*M**3).ln()+PAD<v
    # N(e^v)/e^v is a quadratic polynomial plus one positive exponential.
    C0=C1=C2=D(0)
    for g,c in ds:
        w2=v-D(g*M**2).ln();w3=v-D(g*M**3).ln();x=D(c)/g
        C0+=x*(3*rho*H**2+3*rho**2*((w2-1)*H-logH)+rho**3*(w3*w3/2-w3+1))
        C1+=x*(3*rho*rho*H+rho**3*(w3-1))
        C2+=x*rho**3/2
    surplus=D(A)-rho*M
    assert surplus>0
    C0+=sum(c for g,c in ds)*surplus**3*(-v).exp()
    base=(1+v+v*v/8,1+v/4,D(1)/8)
    return M,tuple(x/y+PAD for x,y in zip((C0,C1,C2),base))

if __name__=='__main__':
    for p in PS[2:]:
        try:print(p,*[(v,*ratios(p,0,v)) for v in ('40','32')])
        except AssertionError:pass
