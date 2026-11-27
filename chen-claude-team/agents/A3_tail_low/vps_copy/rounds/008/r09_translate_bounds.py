"""Rational constants for uniform additive density in each short relative interval."""
from fractions import Fraction as F
from math import isqrt, prod


def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


def main():
    primes=[p for p in range(2,1001) if prime(p)]
    # For the tail p>1000, sum(n^-2)<=1/1000 and sum(n^-3/2)<=2/sqrt(1000).
    B=prod(1+F(3*p-2,p*(p-1)**2) for p in primes)
    assert B/(1-F(4,1000))<F(66,10)
    degree=16
    C=E=F(1)
    for p in primes[1:]:
        gamma=(1+F(1,p))**degree-1
        C*=1+gamma/p
        sqrt_floor=F(isqrt(p*10**12),10**6)
        E*=1+gamma/sqrt_floor
    assert 16*F(1001,1000)**15<17
    assert C/(1-F(17,1000))<680
    # 34/sqrt(1000)<1.1, exp(1.1)<(1-1.1/20)^(-20).
    assert 34**2*100<121*1000
    assert E/(1-F(11,200))**20<140000
    # b>=5e15, hence sqrt(802b)/b<1/2e6.
    assert 802*(2*10**6)**2<5*10**15
    assert 680+F(140000,2*10**6)<681 and 170+F(140000,2*10**6)<171
    assert F(17,16)*F(66,10)/F(229,1000)**2<134
    # Anchor, shift, and denominator log comparisons.
    assert F(24334,10**6)*1601/42**3<F(1,1000)
    assert F(999,1000)*36/43*F(999,1000)>F(83,100)
    assert F(1,4)-F(7,10)/34>F(229,1000)
    assert 1-F(2,36)>F(94,100)
    # If |S|<=b/d, Holder bounds sum_{N in S} K_N/b by (C/d^15)^(1/16).
    assert F(83,100*134)**16 * 360**15>681
    sum_k=1+F(4,3)+F(6,5)+F(8,7)
    assert sum_k==F(491,105)
    assert (F(83*94,100**2*134)/sum_k)**16 * 1800**15>171
    print('B < 6.6, moments < 681*b and 171*b; density divisors 360 and 1800')


if __name__=='__main__':
    main()
