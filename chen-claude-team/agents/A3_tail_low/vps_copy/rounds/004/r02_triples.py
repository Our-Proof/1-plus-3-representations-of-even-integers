"""Integer/rational obstruction to a uniform upper bound for the three-factor term."""
from bisect import bisect_right
from fractions import Fraction
from math import isqrt

Z = 3000
H = 3 * 10**18
A = 4 * 10**18
B = A + 10**16
R = Fraction(65, 64)
SIEVE_LIMIT = 100_000


def log_upper(x):
    k = x.bit_length() - 1
    a = Fraction(x - (1 << k), x + (1 << k))
    series = sum(a**j / j for j in range(1, 34, 2))
    tail = a**35 / (35 * (1 - a*a))
    return k * Fraction(693147180559946, 10**15) + 2 * (series + tail)


def lower_triple_count():
    flags = bytearray([1]) * (SIEVE_LIMIT + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(SIEVE_LIMIT) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((SIEVE_LIMIT - p*p) // p + 1)
    primes = [n for n, flag in enumerate(flags) if flag]
    cap = 0
    edge = Z**3 * R**3
    while edge * R <= H:
        edge *= R
        cap += 1
    assert edge <= H
    bins = []
    cumulative = bisect_right(primes, Z)
    edge = Fraction(Z)
    for _ in range(cap + 1):
        edge *= R
        x = (edge.numerator - 1) // edge.denominator
        pi_lower = bisect_right(primes, x) if x <= SIEVE_LIMIT else int(x / log_upper(x))
        following = max(cumulative, pi_lower)
        bins.append(following - cumulative)
        cumulative = following
    width = 144
    assert 6 * cumulative**3 < 1 << width
    def polynomial(e):
        return sum(population << (width * j * e) for j, population in enumerate(bins))
    p1, p2, p3 = [polynomial(e) for e in (1, 2, 3)]
    packed = p1**3 + 3*p1*p2 + 2*p3
    words = packed.to_bytes((packed.bit_length() + 7) // 8, 'little')
    numerator = sum(int.from_bytes(words[18*j:18*(j+1)], 'little') for j in range(cap + 1))
    count, rem = divmod(numerator, 6)
    assert rem == 0
    return count


if __name__ == '__main__':
    # Independently certify the rational upper bound on log(2) by the atanh series at 1/3.
    a = Fraction(1, 3)
    assert 2*(sum(a**j/j for j in range(1, 34, 2)) + a**35/(35*(1-a*a))) < Fraction(693147180559946, 10**15)
    triples = lower_triple_count()
    print('three-factor integer count lower bound:', triples)
    for d, phi in ((1, 1), (15, 8), (105, 48), (1155, 480)):
        error = 8_020_000_000 + 673_680_000 * (d - 1).bit_length()
        prime_count = (B-A) // (43*phi) - error
        evens = B//(2*d) - A//(2*d)
        peak = (triples * prime_count + evens - 1) // evens
        print('d, prime count lower, number of N, max T3 lower:', d, prime_count, evens, peak)

    # Maximal two-form Selberg denominator, before deleting roots at primes dividing N.
    from functools import lru_cache
    @lru_cache(maxsize=None)
    def maximal_weight(n):
        if n == 1:
            return Fraction(1)
        p = next((p for p in range(2, isqrt(n) + 1) if n % p == 0), n)
        if n % (p*p) == 0:
            return Fraction(0)
        local = Fraction(1) if p == 2 else Fraction(2, p-2)
        return local * maximal_weight(n // p)
    g_upper = sum(maximal_weight(n) for n in range(1, Z+1))
    assert g_upper < 43
    pair_cap = 1_442_250 * 31_622_777
    good = triples - 5 * (H//6000 + 1)
    sum_m = Fraction(30*good, 8) - 30*pair_cap
    print('ceil(1e6 G), pair cap, integer lower for sum M/43:',
          -(-g_upper.numerator*10**6 // g_upper.denominator), pair_cap,
          sum_m // 43)
