"""Upper bounds on 3000-rough four- and five-prime products, at width 3e18."""
from bisect import bisect_right
from fractions import Fraction
from math import factorial

from r05_count import primes_up_to

H = 3 * 10**18
Z = 3000
R = Fraction(101, 100)
LIMIT = 2_000_000
flags = primes_up_to(LIMIT)
primes = [p for p in range(2, LIMIT + 1) if flags[p]]


def prime_count_ceiling(x):
    if x <= LIMIT:
        return bisect_right(primes, x)
    # Rosser--Schoenfeld (3.4): pi(x)<x/(log(x)-1.5).
    # log x >= floor(log2 x)*log 2 > floor(log2 x)*0.693.
    return x * 1000 // (693 * (x.bit_length()-1) - 1500)


def upper(k):
    populations = []
    q_max = (H - 1) // Z**(k-1)
    edge = Fraction(Z)
    cumulative = prime_count_ceiling(Z)
    while edge * Z**(k-1) < H:
        edge *= R
        last = min(q_max, (edge.numerator - 1) // edge.denominator)
        high = max(cumulative, prime_count_ceiling(last))
        populations.append(high - cumulative)
        cumulative = high
    # Burnside cycle index. Prefix-dominated surrogate primes may only
    # reduce the cost of the product after the injective monotone matching.
    width = 160
    assert factorial(k) * cumulative**k < 1 << width
    def power_series(e):
        return sum(c << (width * i * e) for i,c in enumerate(populations))
    a,b,c,d = (power_series(e) for e in (1,2,3,4))
    if k == 4:
        packed = a**4 + 6*a*a*b + 3*b*b + 8*a*c + 6*d
    else:
        packed = (a**5 + 10*a**3*b + 15*a*b*b + 20*a*a*c + 20*b*c
                  + 30*a*d + 24*power_series(5))
    total = 0
    for _ in populations:
        total += packed & ((1 << width)-1)
        packed >>= width
    assert total % factorial(k) == 0
    return total // factorial(k)


if __name__ == "__main__":
    b4, b5 = upper(4), upper(5)
    print(b4, b5, b4+b5)
    print("P3 lower", 2_038_522_722_499_516-b4-b5)
