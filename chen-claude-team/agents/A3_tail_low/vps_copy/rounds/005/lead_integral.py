"""Rational enclosure of the switched Chen integral on [1/8,1/3]."""
from fractions import Fraction as F
from math import factorial


def scaled_value(x, scale):
    # For w>=1, log(w) has a positive artanh series at t=(w-1)/(w+1).
    w = 2 - 3*x
    t = (w-1)/(w+1)
    logarithm = 2*sum(t**j/j for j in range(1,16,2))
    remainder = 2*t**17/(17*(1-t*t))
    denominator = x*(1-x)
    lo = scale*logarithm/denominator
    hi = scale*(logarithm+remainder)/denominator
    return lo.__floor__(), hi.__ceil__()


def integral():
    left, right, n, scale = F(1,8), F(1,3), 512, 10**19
    h = (right-left)/n
    lower = upper = 0
    for i in range(n+1):
        a, b = scaled_value(left + i*h, scale)
        weight = 1 if i in (0,n) else 4 if i%2 else 2
        lower += weight*a
        upper += weight*b
    # On discs of radius 1/16 about the interval, |integrand|<80.
    fourth = factorial(4)*80*16**4
    err = (right-left)**5 * fourth/(180*n**4)
    return lower*h/(3*scale)-err, upper*h/(3*scale)+err


if __name__ == '__main__':
    lo, hi = integral()
    print("outward bounds in units of 1e-12:", (lo*10**12).__floor__(), (hi*10**12).__ceil__())
    assert F(3630837,10**7)<lo<hi<F(363084,10**6)
