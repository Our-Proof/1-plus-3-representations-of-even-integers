"""Certified four- and five-factor upper bounds, using logarithmic prime bins."""

from bisect import bisect_right
from fractions import Fraction
from itertools import accumulate
from math import isqrt

SIEVE_LIMIT = 2_000_000
NUM, DEN = 65, 64
HEIGHTS = (5 * 10**17, 10**18, 2 * 10**18, 3 * 10**18)
CUTOFFS = (2000, 3000, 4000, 5000, 7500, 10000, 15000)


def prime_list(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p::p] = bytes(1 + (limit - p * p) // p)
    return [n for n, ok in enumerate(flags) if ok]


def pi_upper(x, primes):
    if x <= SIEVE_LIMIT:
        return bisect_right(primes, x)
    # Rosser--Schoenfeld (3.4) and a rational lower bound for log x.
    k = x.bit_length() - 1
    ratio = Fraction(x - 2**k, x + 2**k)
    log_lower = k * Fraction(693147, 10**6)
    log_lower += 2 * sum(ratio**j / j for j in (1, 3, 5, 7, 9))
    return int(x / (log_lower - Fraction(3, 2)))


def power_sum_prefixes(bins, max_degree):
    budget = len(bins) - 1
    values = [[0] * (budget + 1) for _ in range(max_degree + 1)]
    values[0][0] = 1
    for k in range(1, max_degree + 1):
        for t in range(1, k + 1):
            for j in range(budget // t + 1):
                shift = t * j
                population = bins[j]
                for cost in range(budget + 1 - shift):
                    values[k][cost + shift] += population * values[k - t][cost]
        if any(v % k for v in values[k]):
            raise ValueError("failed symmetric coefficient")
        values[k] = [v // k for v in values[k]]
    return [list(accumulate(row)) for row in values]


def tail_bounds(z, heights, primes, degrees=(4, 5)):
    smallest_degree = min(degrees)
    limits = {}
    # z**k * (NUM/DEN)**j < H. Factors in bin j cost at least j.
    for H in heights:
        for k in degrees:
            left, right = z**k, H
            j = -1
            while left < right:
                j += 1
                left *= NUM
                right *= DEN
            limits[H, k] = j
    largest = max(limits.values())
    cumulative = pi_upper(z, primes)
    numerator, denominator = z, 1
    bins = []
    qmax = (max(heights) - 1) // z**(smallest_degree - 1)
    for j in range(largest + 1):
        numerator *= NUM
        denominator *= DEN
        last_q = min((numerator - 1) // denominator, qmax)
        # The monotone envelope dominates the true sequence of prefix counts.
        next_total = max(cumulative, pi_upper(last_q, primes))
        bins.append(next_total - cumulative)
        cumulative = next_total
    totals = power_sum_prefixes(bins, max(degrees))
    for H in heights:
        bounds = [totals[k][limits[H, k]] if limits[H, k] >= 0 else 0 for k in degrees]
        yield H, z, (H - 1) // z**(smallest_degree - 1), *bounds, sum(bounds)


if __name__ == "__main__":
    primes = prime_list(SIEVE_LIMIT)
    print("H z max_q four five total")
    for z in CUTOFFS:
        for row in tail_bounds(z, HEIGHTS, primes):
            print(*row)
