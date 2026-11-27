"""Two log-X ranges and the small-modulus form of BMOR 1.2, with directed fractions."""
from r05_dyadic import F,Xmin,eps,eta,log,ceil,decimals,levels
from math import isqrt

primes=[p for p in range(17,128) if all(p%d for d in range(2,isqrt(p)+1))]
def bound(xlog,low):
    up=lambda r:F(ceil((xlog+log(r)[1])*10**8),10**8)
    u=[up(F(8+j,8*101)) for j in range(1,9)]
    norm=F(2,1+F(2,Xmin))
    primary=norm*F(276,101)*(F(1,8)-eps-4*eta/low**3)*sum(1/y for y in u)
    hundred=norm*2*((1-eps)/100 - F(3,840*(low+4)))/up(2)
    total=primary+hundred
    for i,q in enumerate(primes[1:],1):
        K,c=levels.get(q,(31,6))
        m=q-1-K
        # Both the complement and the positive union give the indicated common lower bound.
        mass=F(K,q-1)
        cost=F(min(K,m),840)
        for r in primes[:i]:
            n=K-K//r
            mass-=F(n,(q-1)*(r-1))
            cost+=F(n,840 if q*r<=10000 else 160)
        good=(1-eps)*mass-F(3,low)*cost-3*eta/low**3
        if good<=0:continue
        total+=norm*F(c,101)*good/u[-1]
        if q in (31,43,73,97,109,113,127):print(xlog,low,q,decimals(total))
    return total
if __name__=='__main__':
    assert 65-log(101)[1]>60
    v=min(bound(65,37),bound(67,60))
    print('lower on both domains',decimals(v),'3/28 strict margin',decimals(v-F(3,28)))
    assert v>F(3,28)
    assert 67-log(101)[1]+log(1-eps)[0]>62 and 67+log(1-eps)[0]>66
    ceiling=276*(1+eps+3*eta/62**3)
    for q in primes[1:]:
        K,c=levels.get(q,(31,6))
        ceiling+=c*((1+eps)*F(K,q-1)+3*eta/62**3+F(3*min(K,q-1-K),840*62))
    norm=2/(1-2*F(1,Xmin))
    ceiling=norm*ceiling/(101*62)+norm*2*((1+eps)/100+F(3,840*66))/66
    assert ceiling<F(118276,10**6)
    print('strict upper for these finite tables at X=exp(67)',ceil(ceiling*10**12)/10**12)
