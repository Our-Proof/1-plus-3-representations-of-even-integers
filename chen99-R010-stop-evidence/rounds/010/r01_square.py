"""Finite-window positive square envelopes for the medium part of the ordinary sieve."""
from decimal import Decimal as D
from functools import lru_cache
from math import isqrt

@lru_cache(None)
def alternatives(inverse_product):
    limit=4000
    flags=bytearray([1])*(limit+1)
    for p in range(2,isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p]=bytes((limit-p*p)//p+1)
    primes=[p for p in range(3,limit+1,2) if flags[p]]
    lengths={3,5,8,13,21,32,48,70,100,150,220,320,450}
    theta_values=[D('.5'),D('.75'),D('.9'),D(1)]
    rows=[]; wheel_mass=D(1);wheel_log=D(0)
    for j in range(13):
        H=s1=s2=D(0)
        for n,p in enumerate(primes[j:j+max(lengths)],1):
            h=1/D(p-2)
            b=1+h
            H+=h;s1+=b;s2+=b*b
            if n not in lengths:
                continue
            cap=wheel_log+D(p).ln()+D(primes[j+n-2]).ln()+D('1e-25')
            for theta in theta_values:
                factor=theta/(1+H)
                mass=1-(2*theta-theta*theta)*H/(1+H)
                err=max(D(0),inverse_product*wheel_mass*mass-1)+D('1e-24')
                C=factor*s1
                norm=(1<<j)*(1+2*C+C*C-2*factor*factor*s2)+D('1e-18')
                rows.append((cap,err,norm))
        wheel_log+=D(primes[j]).ln();wheel_mass*=1-1/D(primes[j]-1)
    minimal=[]
    for cap,err,norm in sorted(rows):
        if not any(e<=err and n<=norm for _,e,n in minimal):
            minimal.append((cap,err,norm))
    return [(cap,e,D(1),n,D(0)) for cap,e,n in minimal]

def install():
    import r01_jointcost, r01_reverse
    original=r01_jointcost.weights
    def weights(*args,**kwargs):
        rows=original(*args,**kwargs)
        inv=1+next(ep for cap,ep,_,_,_ in rows if cap==0)
        return rows+alternatives(inv)
    r01_jointcost.weights=weights
    r01_reverse.weights=weights

if __name__=='__main__':
    from r01_verify import D,costs
    import sys
    from decimal import ROUND_CEILING
    S,S1=map(D,sys.argv[1:3])
    step=D(sys.argv[3]) if len(sys.argv)>3 else D('.15')
    install()
    for side,cost in costs(S,S1,D('.093'),D('.21'),D('.496'),D('.492'),step,bonf=True):
        print(side,cost.quantize(D('1e-9'),rounding=ROUND_CEILING),flush=True)
