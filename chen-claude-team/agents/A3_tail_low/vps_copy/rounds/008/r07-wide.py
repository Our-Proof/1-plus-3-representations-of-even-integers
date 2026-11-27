"""Endpoint, normalization, and elementary residual checks for wide classes."""
from math import gcd, prod, factorial, isqrt
from fractions import Fraction
from r07_pair_windows import good_table

A=4*10**18
B=401*10**16
W=469_793_440_547
good=good_table(4000)

def obstacles(mod,lo,hi):
    return [d for d in range(lo,hi+1,2) if gcd(d,mod)==1 and not good[d]]

def main():
    assert (A%210,B%210)==(130,50)
    assert ((A+209)//210)*210==A+80 and B//210*210==B-50
    assert B//210-(A-1)//210==47_619_047_619_048
    assert 7_821_892_598_334_592-7_821_422_804_894_045==W
    prime=A+49
    factors=(2,13,487,4623217,8541289)
    assert prime-1==8*prod(factors)
    assert all(all(p%i for i in range(2,isqrt(p)+1)) for p in factors)
    assert pow(3,prime-1,prime)==1
    assert all(gcd(pow(3,(prime-1)//p,prime)-1,prime)==1 for p in factors)
    log_cap=Fraction(42_835_323,10**6)
    assert sum(log_cap**k/factorial(k) for k in range(100))>B
    count=W*Fraction(4284,100)/log_cap
    assert -(-count.numerator//count.denominator)==469_844_735_221
    assert obstacles(210,3,1725)==[1331,1573]
    assert 12810%210==0 and (12810-1331)%13==(12810-1573)%17==0
    assert 46410==210*13*17 and (1890-1331)%13==0 and 1890%210==0
    pr=(2,3,5,7,11,13,17,19,23,29,31,37,41)
    m31=prod(p for p in pr if p<=31 and p!=7)
    m37=37*m31
    m41=41*m37
    assert (m31,m37,m41)==(28_651_498_590,1_060_105_447_830,43_464_323_361_030)
    assert obstacles(m31,3,1551)==[343] and obstacles(m31,345,1893)==[1813]
    assert obstacles(m37,3,1855)==[343] and obstacles(m37,345,2197)==[2009,2107]
    assert obstacles(m41,345,2067)==[]
    assert (1813-343,2009-343,2107-343)==(1470,1666,1764)
    assert [d for d in range(3,1856,2) if not any(good[d+t] for t in (0,2,4))]==[1771]
    assert good[1777]
    print('end multipliers and uniform witness mass', A+80,B-50,W)
    print('conditional translated bin counts:',[(n,(W+n-1)//n) for n in (738,775,862,927)])
    print('unconditional Goldbach bin lower:',((A-6)//1476+861)//862)


if __name__=='__main__':
    main()
