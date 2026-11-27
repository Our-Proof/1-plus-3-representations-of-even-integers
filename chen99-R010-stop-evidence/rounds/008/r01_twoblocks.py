"""Products of two positive Bonferroni windows after an exact wheel."""
from decimal import Decimal as D
from functools import lru_cache
from math import comb,isqrt

@lru_cache(None)
def alternatives(inverse):
    N=5000
    flags=bytearray([1])*(N+1)
    for p in range(2,isqrt(N)+1):
        if flags[p]:flags[p*p::p]=bytes((N-p*p)//p+1)
    primes=[p for p in range(3,N+1,2) if flags[p]]
    @lru_cache(None)
    def window(start,size,degree):
        ps=primes[start:start+size]
        e=[D(1)]+[D(0)]*degree
        for p in ps:
            g=1/D(p-1)
            for i in range(degree,0,-1):e[i]+=g*e[i-1]
        B=sum(x if i%2==0 else -x for i,x in enumerate(e))
        cost=sum(comb(size,i) for i in range(degree+1))
        cap=sum(D(p).ln() for p in ps[-degree:])
        return B,cap,cost
    rows=[];wheel=D(1);wlog=D(0)
    for j in range(9):
        for left in (4,7,12,20,32,55):
            for right in (5,9,15,25,40,65,100,150,250,420):
                for d1,d2 in ((2,2),(2,4),(4,2)):
                    v1,h1,A1=window(j,left,d1)
                    v2,h2,A2=window(j+left,right,d2)
                    err=max(D(0),inverse*wheel*v1*v2-1)+D('1e-26')
                    rows.append((wlog+h1+h2+D('1e-27'),err,D((1<<j)*A1*A2)))
        p=primes[j];wheel*=1-1/D(p-1);wlog+=D(p).ln()
    pareto=[]
    for cap,err,A in sorted(rows):
        if not any(e<=err and B<=A for _,e,B in pareto):
            pareto.append((cap,err,A))
    return [(cap,err,D(1),A,D(0)) for cap,err,A in pareto]
