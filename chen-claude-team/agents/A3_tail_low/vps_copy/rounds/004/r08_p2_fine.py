"""Fine-bin upper bounds for 3- and 4-almost primes; all arithmetic is exact."""

import sys
from bisect import bisect_right
from fractions import Fraction
from math import factorial
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "003"))
from r08_grid import SIEVE_LIMIT, prime_list

DIGIT_BYTES = 20
DIGIT = 1 << (8 * DIGIT_BYTES)


def dusart_upper(x, primes):
    if x <= SIEVE_LIMIT:
        return bisect_right(primes, x)
    k = x.bit_length() - 1
    a = Fraction(x - 2**k, x + 2**k)
    log_lower = k * Fraction(693147, 10**6) + 2 * sum(a**j / j for j in (1, 3, 5, 7, 9))
    return int(x / (log_lower - Fraction(11, 10)))


def encoded_power(bins, t, cutoff):
    buf = bytearray((cutoff + 1) * DIGIT_BYTES)
    for j, count in enumerate(bins[:cutoff // t + 1]):
        start = t * j * DIGIT_BYTES
        buf[start:start + DIGIT_BYTES] = count.to_bytes(DIGIT_BYTES, "little")
    return int.from_bytes(buf, "little")


def cycle_polynomial(bins, degree, cutoff):
    P = [0] + [encoded_power(bins, t, cutoff) for t in range(1, degree + 1)]
    modulus = DIGIT ** (cutoff + 1)
    square = P[1]**2 % modulus
    if degree == 3:
        return (square * P[1] + 3 * P[1] * P[2] + 2 * P[3]) % modulus
    if degree == 4:
        return (square**2 + 6 * square * P[2] + 3 * P[2]**2 +
                8 * P[1] * P[3] + 6 * P[4]) % modulus
    raise ValueError(degree)


def bounds(z, heights, primes, d=256):
    # The powers are exact rationals (1+1/d)**j.
    if z**5 < max(heights):
        raise ValueError("additional factor degrees required")
    max_q = (max(heights) - 1) // z**2
    base_total = dusart_upper(z, primes)
    previous = base_total
    bins = []
    limits = {(H, k): -1 for H in heights for k in (3, 4)}
    u = v = 1
    while z**3 * u < max(heights) * v:
        j = len(bins)
        for H, k in limits:
            if z**k * u < H * v:
                limits[H, k] = j
        u *= d + 1
        v *= d
        stop = min((z * u - 1) // v, max_q)
        current = max(previous, dusart_upper(stop, primes))
        bins.append(current - previous)
        previous = current
    if 24 * (sum(bins) + 1)**4 >= DIGIT - 1:
        raise ValueError("possible digit carry")
    polys = {}
    for k in (3, 4):
        cutoff = max(limits[H, k] for H in heights)
        if cutoff >= 0:
            polys[k] = cycle_polynomial(bins, k, cutoff)
    for H in heights:
        counts = []
        for k in (3, 4):
            cutoff = limits[H, k]
            packed = polys[k] % (DIGIT**(cutoff + 1)) if cutoff >= 0 else 0
            total = packed % (DIGIT - 1)
            if total % factorial(k):
                raise ValueError("incomplete permutation orbit")
            counts.append(total // factorial(k))
        yield H, z, *counts, sum(counts)


if __name__ == "__main__":
    primes = prime_list(SIEVE_LIMIT)
    heights = [10**16, 10**17, 5 * 10**17, 10**18, 3 * 10**18, 399 * 10**16]
    for z in (10000, 20000, 30000, 50000, 80000, 100000):
        for row in bounds(z, heights, primes):
            print(*row, flush=True)
