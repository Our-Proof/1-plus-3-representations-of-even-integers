"""Lower bounds for distinct N=c*p with c=2 or c-1 an odd prime, c<=1000."""
from collections import defaultdict
from fractions import Fraction as F
from math import gcd, isqrt

A, B = 4*10**18, 401*10**16
W = 3*5*7*11*13


def twice_atanh(t):
    poly = sum(2*t**k/k for k in range(1, 16, 2))
    return poly, poly+2*t**17/(17*(1-t*t))


LOG2 = twice_atanh(F(1, 3))


def log_bounds(x):
    k = x.bit_length()-1
    small = twice_atanh(F(x-2**k, x+2**k))
    return tuple(k*l+s for l,s in zip(LOG2,small))


def pi_approx(x, logx, c):
    return x/logx*(1+1/logx+c/logx**2)


def ceil(x):
    return -(-x.numerator//x.denominator)


def prime(t):
    return t>=2 and all(t%d for d in range(2,isqrt(t)+1))


def main():
    by_gcd = defaultdict(int)
    coeffs = [c for c in range(2,1001,2) if c==2 or prime(c-1)]
    for c in coeffs:
        low = (A+2**23+1)//c
        high = B//c
        assert low>2953652287 and low>1000
        lower = pi_approx(high,log_bounds(high)[1],F(2))
        upper = pi_approx(low,log_bounds(low)[0],F(2334,1000))
        count = lower.numerator//lower.denominator - ceil(upper)
        assert count>0
        by_gcd[gcd(c,W)] += count
    # The earlier stand-alone 257-point certificate may share targets.
    print(len(coeffs),sum(by_gcd.values()),'after subtracting 257:',sum(by_gcd.values())-257)
    for d,n in sorted(by_gcd.items()):
        print('D',d,'family lower',n,'after conservative isolated deduction',n-257)
    r = 1414213573
    n = 2*r*r
    assert prime(r) and gcd(n,W)==1 and A+2**23<n<B
    assert (2*r-1)%5==0 and (r*r-1)%(r-1)==0
    print('ordinary obstruction for the divisor construction:', n)


if __name__=='__main__':
    main()
