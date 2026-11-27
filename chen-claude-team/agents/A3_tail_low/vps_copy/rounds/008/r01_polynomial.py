"""Finite sign polynomials on the number of distinct prime divisors in a window."""
from decimal import Decimal as D
from fractions import Fraction as Q
from functools import lru_cache
from math import comb,isqrt,prod

def coefficients(roots,lower):
    degree=2*len(roots)+int(lower)
    def value(t):
        return Q(1-t if lower else 1)*prod(Q((t-k)*(t-k-1),k*(k+1)) for k in roots)
    return [sum((-1)**(i-j)*comb(i,j)*value(j) for j in range(i+1)) for i in range(degree+1)]

def number(x):
    return D(x.numerator)/x.denominator

@lru_cache(None)
def alternatives(inv_upper):
    T=1500000; precision=1<<85
    sieve=bytearray([1])*(T+1)
    for p in range(2,isqrt(T)+1):
        if sieve[p]:sieve[p*p::p]=bytes((T-p*p)//p+1)
    primes=[p for p in range(3,T+1,2) if sieve[p]]
    moments=[D(1)]+[D(0)]*5
    inv=precision
    for p in primes:
        inv=inv*(p-1)//(p-2)
        g=1/D(p-1)
        for i in range(5,0,-1):moments[i]+=g*moments[i-1]
    inv_lower=D(inv)/precision
    upper_polys=[coefficients(r,False) for r in [(2,),(3,),(4,),(1,3),(1,4),(2,3),(2,4),(2,5)]]
    lower_polys=[coefficients(r,True) for r in [(),(1,),(2,),(3,),(4,),(1,3),(1,4),(2,3),(2,4),(2,5),(3,5)]]
    snapshots={4,6,9,13,18,25,35,50,70,100,145,210,300,450,600}
    high=[];low=[];wheel_log=D(0);wheel_value=D(1)
    for j in range(11):
        local=[D(1)]+[D(0)]*4
        for n,p in enumerate(primes[j:j+max(snapshots)],1):
            g=1/D(p-1)
            for i in range(min(4,n),0,-1):local[i]+=g*local[i-1]
            if n not in snapshots:continue
            for c in upper_polys:
                degree=len(c)-1
                if degree>=n:continue
                mass=sum(number(x)*e for x,e in zip(c,local))
                err=max(D(0),inv_upper*wheel_value*mass-1)+D('1e-26')
                cap=wheel_log+sum(D(p).ln() for p in primes[j+n-degree:j+n])+D('1e-27')
                norm=number((1<<j)*sum(abs(x)*comb(n,i) for i,x in enumerate(c)))+D('1e-22')
                high.append((cap,err,norm))
        n=len(primes)-j
        for c in lower_polys:
            degree=len(c)-1
            mass=sum(number(x)*e for x,e in zip(c,moments))
            if mass<=D('1e-25'):continue
            err=max(D(0),1-inv_lower*wheel_value*mass)+D('1e-25')
            cap=wheel_log+sum(D(p).ln() for p in primes[-degree:])+D('1e-27')
            norm=number((1<<j)*sum(abs(x)*comb(n,i) for i,x in enumerate(c)))+D('1e-20')
            low.append((cap,err,norm))
        g=1/D(primes[j]-1)
        for i in range(1,len(moments)):moments[i]-=g*moments[i-1]
        wheel_log+=D(primes[j]).ln();wheel_value*=1-g
    def pareto(rows):
        out=[]
        for cap,err,A in sorted(rows):
            if not any(e<=err and c<=A for _,e,c in out):out.append((cap,err,A))
        return out
    return [(cap,e,D(1),A,D(0)) for cap,e,A in pareto(high)]+[(cap,D('1e30'),e,D(1),A) for cap,e,A in pareto(low)]
