"""Integer-only bounds for products of three, four, or five primes in (1000, Q]."""
from math import factorial, isqrt
from fractions import Fraction

H = 5 * 10**17
BASE = 1000
WIDTH = 128
MASK = (1 << WIDTH) - 1


def primes_up_to(limit):
    flags = bytearray(b"\1") * (limit + 1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((limit - p*p) // p + 1)
    return flags


def count_bins(flags, limit):
    # Row j contains primes in [1000(101/100)^j, 1000(101/100)^(j+1)).
    population = []
    boundary = Fraction(BASE)
    left = BASE
    while left <= limit:
        boundary = boundary * 101 / 100
        right = -(-boundary.numerator // boundary.denominator)
        population.append(sum(flags[left:min(limit + 1, right)]))
        left = right
    return population


def cutoff(k, upper):
    # Positive lower endpoints use strict <H. Upper endpoints allow equality.
    bound = Fraction(BASE**k)
    if not upper:
        bound *= Fraction(101, 100)**k
    i = -1
    while (bound < H if upper else bound <= H):
        i += 1
        bound = bound * 101 / 100
    return i


def count_products(k, limit, flags, upper):
    pop = count_bins(flags, limit)
    series = {e: sum(c << (WIDTH * j * e) for j, c in enumerate(pop))
              for e in range(1, k + 1)}
    a, b, c = series[1], series[2], series[3]
    # Cycle index of the permutations of the k prime positions.
    if k == 3:
        packed = a**3 + 3*a*b + 2*c
    elif k == 4:
        packed = a**4 + 6*a*a*b + 3*b*b + 8*a*c + 6*series[4]
    else:
        assert k == 5
        packed = (a**5 + 10*a**3*b + 15*a*b*b + 20*a*a*c + 20*b*c
                  + 30*a*series[4] + 24*series[5])
    # All coefficients are nonnegative and smaller than 2^WIDTH.
    assert factorial(k) * limit**k < 1 << WIDTH
    total = 0
    for _ in range(cutoff(k, upper) + 1):
        total += packed & MASK
        packed >>= WIDTH
    count, rem = divmod(total, factorial(k))
    assert rem == 0
    return count


def rankin_upper(flags, limit):
    # w/K bounds (1000/p)^(3/2) from above, independently of any bins.
    scale = 10**6
    weights = [1 + isqrt((scale**2 * BASE**3) // p**3)
               for p in range(1001, limit + 1) if flags[p]]
    powers = [0] + [sum(w**n for w in weights) for n in range(1, 6)]
    symmetric = [1]
    for n in range(1, 6):
        numerator = sum(symmetric[n-j] * powers[j] for j in range(1, n+1))
        symmetric.append(numerator // n)
        assert numerator % n == 0
    assert 11181**2 > 500**3
    return (11181 * symmetric[5]) // scale**5


if __name__ == "__main__":
    full_five_limit = (H - 1) // 1009**4
    cap = 3_000_000
    flags = primes_up_to(cap)
    for n, limit, upper in ((5, full_five_limit, True),
                             (4, cap, False), (3, cap, False)):
        count = count_products(n, limit, flags, upper)
        print(f"k={n} upper={upper} limit={limit} count={count}")
    print("unbinned rankin upper", rankin_upper(flags, full_five_limit))
    raw = Fraction(H-2, 43) * Fraction(9, 32)
    tail = sum(Fraction(1, r-1) for r in range(13, 998) if flags[r])
    lower = raw * (1 - tail) - 2624 * 22 * 10**9
    first = lower.numerator // lower.denominator + 1
    print("all rough witnesses lower", first)
    print("P4 witnesses lower", first - count_products(5, full_five_limit, flags, True))
