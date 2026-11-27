"""Integer certificate for the relative Selberg numerator error on finite log N boxes."""
from fractions import Fraction as F
from math import isqrt

scale = 10**10


def up(num, den):
    return (num + den - 1) // den


def cubert_floor(n):
    low, high = 0, 1 << ((n.bit_length() + 2) // 3)
    while high - low > 1:
        mid = (high + low) // 2
        if mid**3 <= n:
            low = mid
        else:
            high = mid
    return low


def upper_local(p):
    k = cubert_floor(p * scale**3)
    d = F(p - 1, p - 2) * (1 + F(scale**2, k**2))
    d /= 1 + F(2*k*scale + k*k, scale**2*p*(p-2))
    return up(d.numerator*scale, d.denominator)


def exp_lower(t):
    term = total = F(1)
    for degree in range(1, 121):
        term *= t / degree
        total += term
    return total


def box_constant(lo, hi):
    # e < 2.719 by the expansion through degree 7 and geometric tail.
    upper_n = up(2719**hi, 1000**hi)
    primorial, max_count = 1, 0
    for p in primes:
        primorial *= p
        if primorial > upper_n:
            break
        max_count += 1
    assert primorial > upper_n
    tail = F(3999,3998)*F(251,250)
    assert tail*scale < factors[max_count - 1]
    product = scale
    for c in factors[:max_count]:
        # At most max_count factors. Padding by upper factors >= 1 is valid.
        assert c >= scale
        product = up(product*c, scale)
    K = F(17000,757)*F(product,scale)
    return max_count, K


def display_up(x, digits):
    q = up(x.numerator * 10**digits, x.denominator)
    return f'{q//10**digits}.{q%10**digits:0{digits}d}'


primes = [p for p in range(3, 4001, 2)
          if all(p % n for n in range(3, isqrt(p) + 1, 2))]
factors = sorted([upper_local(p) for p in primes], reverse=True)
boxes = [(350, 400, 38689), (400, 450, 39196), (450, 500, 39614),
         (500, 550, 39999), (550, 600, 40320), (600, 750, 41275),
         (750, 1000, 42561)]
for lo, hi, log_radius_millis in boxes:
    count, K = box_constant(lo, hi)
    relative = K / exp_lower(F(2*lo,75))
    assert K/exp_lower(F(log_radius_millis, 3000)) < F(458, 100000)
    if lo == 450:
        assert K/exp_lower(F(17606, 100000)*lo/6) < F(458, 100000)
    print(lo, hi, count, display_up(K, 4), display_up(relative, 10), log_radius_millis)
    assert lo < 500 or relative < F(458,100000)
