"""A uniform primitive-candidate bound for the signed cubic Chen construction."""
from fractions import Fraction
from itertools import count
from math import gcd, isqrt, prod
from lead_fixed_wheel import sieve_bounds
from lead_fixed_cubic import parameters, minus_factors, minus_order
from lead_cubic_goldbach import certificate_valid, witness
from lead_smooth23 import probable_filter

H = 4*10**18
SHORT = 919522
Z = 227


def rational_cover():
    # X,Y are inclusive upper limits for p,q in [3,X] x [3,Y].
    end = H-1
    for i,j in ((21,13),(21,14),(22,14),(23,14)):
        b,c = 2**i,3**j
        x,y,m = b**3-1,(c-1)**3-1,SHORT*b*c
        assert min(x,y)-2 >= m
        left,right = m+5,x+y-m+1
        assert left <= end+1 <= right
        end = right
    assert end >= (6*SHORT+8)**3
    # Beyond this, least powers for the whole target give at least (x-8)/6
    # positions, where x is the real cube root of N.
    return end


def is_prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


def finite_bound(primes, bounds, length, bits, z=Z):
    j = primes.index(z)+1
    lo,_ = bounds(length,j)
    # The i-th distinct prime divisor of N above Z is at least the i-th
    # prime above Z. Its single forbidden class has at most ceil(length/p)
    # positions. The other local restrictions survive the affine pullback.
    factors = 1
    loss = divisor_count = 0
    for p in count(z+2,2):
        if not is_prime(p):
            continue
        factors *= p
        if factors >= 1<<bits:
            return divisor_count,lo,loss,lo-loss
        divisor_count += 1
        loss += bounds((length+p-1)//p,j)[1]


def large_range():
    primes = [p for p in range(5,Z+1) if is_prime(p)]
    density = prod(Fraction(p-2,p) for p in primes)
    error = 3**len(primes)
    first = next(p for p in range(Z+1,2*Z) if is_prime(p))
    assert (2*first)**7 <= first*(first-1)**7
    # N^(4/21) * density >= 14 * 3^d for all N >= 2^600.
    assert (1 << (600*4))*density.numerator**21 >= (14*error*density.denominator)**21
    assert error >= 1088
    return len(primes),first


def construct(n):
    """Find a primitive prime pair on the progression covered by the proof."""
    if n < H or n % 2:
        raise ValueError('expected even n >= 4e18')
    b,c,sign,_ = parameters(n)
    options = [(2**i,3**j) for i,j in ((21,13),(21,14),(22,14),(23,14))]
    options.append((b,c))
    probable = probable_filter()
    for b,c in options:
        lo,hi = max(3,n-b**3+1),min(n-3,(c-1)**3-1)
        step = b*c
        if hi-lo+1 < SHORT*step:
            continue
        q0 = sign+c*((n-1-sign)*pow(c,-1,b)%b)
        q0 += ((lo-q0+step-1)//step)*step
        for q in range(q0,hi+1,step):
            p=n-q
            if gcd(p,q)>1 or not probable(q) or not probable(p):
                continue
            w=witness(p,b,2)
            if w is None:continue
            if sign>0:
                t=witness(q,c,3)
                if t is None:continue
                assert certificate_valid(q,c,3,t)
            else:
                t=next((a for a in range(3,128) if minus_order(q,c,a)),None)
                if t is None or minus_factors(q,c) is not None:continue
            assert certificate_valid(p,b,2,w)
            assert (p-1)%b==(q-sign)%c==0 and p+q==n
            print('primitive witness N,p,q,B,C,sign,w,t,step index',
                  n,p,q,b,c,sign,w,t,(q-q0)//step)
            return
    raise ValueError(('no prime pair found',n))


def verify():
    print('four-interval cover ends',rational_cover())
    primes,bounds=sieve_bounds(Z,(5005,1485,70510))
    cases=((SHORT,70),(1500000,130),(10**8,600))
    assert (6*cases[1][0]+8)**3 <= 1<<70
    assert (6*cases[2][0]+8)**3 <= 1<<130
    for length,bits in cases:
        row=finite_bound(primes,bounds,length,bits)
        assert row[-1]>=1088
        print('K, upper N exponent, divisor count, rough lower, gcd loss, primitive lower',
              length,bits,*row)
    print('large range: number of small moduli and first possible larger divisor',large_range())


if __name__=='__main__':
    from sys import argv
    if len(argv)>1:
        for target in argv[1:]:
            construct(int(target))
    else:
        verify()
