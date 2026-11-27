"""Normalize the ordinary Selberg mean after retaining finitely many divisors of N."""
from bisect import bisect_right
from functools import cache
from fractions import Fraction as F
from decimal import Decimal as D
from itertools import combinations
from math import prod
from r10_euler import SCALE,model,primes

@cache
def prefixes():
    product=[1];lower=[SCALE];upper=[SCALE]
    for p in primes:
        product.append(product[-1]*p)
        lower.append(lower[-1]*(p-1)//(p-2))
        upper.append((upper[-1]*(p-1)+p-3)//(p-2))
    return product,lower,upper

@cache
def ratio(limit,count):
    pprod,lower,upper=prefixes()
    unit=10**(11*limit)
    nmax=(271828182846**limit+unit-1)//unit
    large=F(3999,3998)**(limit//8)
    best=max(F(1),large)
    for j,p in enumerate(primes,1):
        if p>=4000:break
        if j<count:continue
        smallest=pprod[count-1]*p
        if smallest>nmax:continue
        stop=bisect_right(pprod,(nmax//smallest)*pprod[j])-1
        assert stop<len(primes)
        best=max(best,F(upper[stop]*upper[j-count],lower[j]**2))
    return best

@cache
def short_moment(a,b,count):
    mass,vals,tail=model(a,b)
    assert tail<vals[count-1]
    for v in vals[:count]:
        mass=(mass*v+SCALE-1)//SCALE
    return (mass+SCALE-1)//SCALE

@cache
def mask_ratio(limit,count,must,absent):
    # must and absent exhaust the chosen local primes, all at or below p_count.
    pprod,lower,upper=prefixes()
    assert max((*must,*absent),default=1)<=primes[count-1]
    unit=10**(11*limit)
    nmax=(271828182846**limit+unit-1)//unit
    known=prod((F(p-1,p-2) for p in must),start=F(1))
    large=F(3999,3998)**(limit//8)/known
    best=max(1/known,large)
    free=count-len(must); assert free>0
    prunes=set((*must,*absent))
    allowed=[]
    for j,p in enumerate(primes,1):
        if p>=4000:break
        if p not in prunes:allowed.append(p)
        if p<max(must,default=1) or p in absent or len(allowed)<free:continue
        smallest=prod(must)*(prod(allowed[:free]) if p in must else p*prod(allowed[:free-1]))
        if smallest>nmax:continue
        stop=bisect_right(pprod,(nmax//smallest)*pprod[j])-1
        assert stop<len(primes)
        selected=known*prod((F(q-1,q-2) for q in allowed[-free:]),start=F(1))
        best=max(best,F(upper[stop],lower[j])/selected)
    return best

@cache
def mask_params(limit,count,local=(3,5,7)):
    masks={}
    for j in range(len(local)+1):
        for present in combinations(local,j):
            missing=tuple(p for p in local if p not in present)
            x=mask_ratio(limit,count,present,missing)
            masks[present]=D(x.numerator)/D(x.denominator)+D('1e-36')
    moments=tuple((a,b,short_moment(a,b,count+2)) for a,b in ((9,16),(7,12),(3,5)))
    return masks,moments

if __name__=='__main__':
    for L in (100,150,200,250,300,350,400):
        best=(D('Infinity'),None)
        for count in (5,8,10,12,15,18,20,24,30,36):
            p=ratio(L,count); r=D(p.numerator)/p.denominator
            for a,b in ((9,16),(7,12),(3,5)):
                c=short_moment(a,b,count)
                e=c*(-(1-D(a)/b)*D('.08')*L).exp()
                bound=r*(1+e)**2
                if bound<best[0]:best=(bound,(count,a,b,r,e))
        print(L,'bound',round(best[0],8),'(count,sigma,ratio,error)',best[1][0:3],round(best[1][3],8),round(best[1][4],8),flush=True)
