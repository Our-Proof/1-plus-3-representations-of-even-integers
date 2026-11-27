"""Small exact wheels times a finite even Bonferroni polynomial."""
from decimal import Decimal as D
from functools import lru_cache
from math import comb,isqrt

@lru_cache(None)
def alternatives(inv_product):
    bound=5000
    sieve=bytearray([1])*(bound+1)
    for p in range(2,isqrt(bound)+1):
        if sieve[p]:sieve[p*p::p]=bytes((bound-p*p)//p+1)
    primes=[p for p in range(3,bound,2) if sieve[p]]
    snapshots={4,6,9,13,18,25,35,50,70,100,145,210,300,450,600}
    cap_wheel=D(0);V_wheel=D(1)
    output=[]
    for j in range(11):
        elementary=[D(1)]+[D(0)]*6
        for n,p in enumerate(primes[j:j+max(snapshots)],1):
            g=1/D(p-1)
            for i in range(min(6,n),0,-1):elementary[i]+=g*elementary[i-1]
            if n not in snapshots:continue
            for degree in (2,4,6):
                if degree>=n:continue
                B=sum(v if i%2==0 else -v for i,v in enumerate(elementary[:degree+1]))
                err=max(D(0),inv_product*V_wheel*B-1)+D('1e-26')
                cap=cap_wheel+sum(D(v).ln() for v in primes[j+n-degree:j+n])+D('1e-27')
                count=(1<<j)*sum(comb(n,i) for i in range(degree+1))
                output.append((cap,err,D(1),D(count),D(0)))
        p=primes[j];cap_wheel+=D(p).ln();V_wheel*=1-1/D(p-1)
    pareto=[]
    for row in sorted(output,key=lambda r:(r[0],r[1],r[3])):
        if not any(r[1]<=row[1] and r[3]<=row[3] for r in pareto):
            pareto.append(row)
    return pareto
