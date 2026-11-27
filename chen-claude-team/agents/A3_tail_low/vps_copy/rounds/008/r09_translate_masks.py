"""CRT multiplier certificates and exact density constants for all gcd(N,15015) classes."""
from fractions import Fraction as F
from math import gcd,isqrt,prod

W=15015
LIMIT=464561
base_primes=(3,5,7,11,13)
ordinary=(1,3,5,7,11,13,17,19,23,29,31)


def main():
    prime=bytearray([1])*(LIMIT+1)
    prime[:2]=bytes(2)
    for p in range(2,isqrt(LIMIT)+1):
        if prime[p]:
            prime[p*p::p]=bytes((LIMIT-p*p)//p+1)
    least={1:1}
    for p in range(3,LIMIT+1,2):
        if prime[p] and gcd(p,W)==1:
            least.setdefault(p%W,p)
    units=[a for a in range(W) if gcd(a,W)==1]
    assert len(units)==5760 and all(a in least for a in units)
    assert max(least.values())==LIMIT and least[14111]==LIMIT
    assert all(s==1 or prime[s] for s in ordinary)
    assert all(any(gcd(s-a,W)==1 for s in ordinary) for a in units)
    assert sum(1 if s==1 else 1+F(1,s) for s in ordinary)<13
    assert 5760*F(18,17)<6100
    # u>b/465000 > exp(23); the residual factor fits the same harmonic/pair proof.
    assert F(17,16)*F(66,10)/(F(1,4)-F(7,10*23))**2<150
    assert F(17,16)*F(66,10)/(F(1,4)-F(7,10*32))**2<136
    assert 1-F(131,10*36)>F(63,100)
    assert 1-F(35,10*36)>F(9,10)
    assert (F(83*63,100**2*150*6100))**16 * 7100000**15>681
    assert (F(83*90,100**2*136*13))**16 * 6200**15>681
    print('5760 unit classes covered, maximum least representative',LIMIT)
    print('density > b/7100000 in every gcd mode; > b/6200 for gcd=1')


if __name__=='__main__':
    main()
