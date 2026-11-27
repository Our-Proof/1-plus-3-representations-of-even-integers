"""Bound rough products by exact counts of multisets in logarithmic bins."""

from fractions import Fraction
from math import comb, isqrt

H = 5 * 10**17
BASE = 1000
WIDTH = 16


def prime_flags(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p::p] = bytes(1 + (limit - p * p) // p)
    return flags


def multiset_count(bins, degree, budget):
    counts = [[0] * (budget + 1) for _ in range(degree + 1)]
    counts[0][0] = 1
    for j, population in enumerate(bins):
        if population == 0:
            continue
        for k in range(degree, 0, -1):
            for t in range(1, k + 1):
                ways = comb(population + t - 1, t)
                shift = j * t
                for cost in range(budget + 1 - shift):
                    counts[k][cost + shift] += ways * counts[k - t][cost]
    return sum(counts[degree])


def power_sum_count(bins, degree, budget):
    # Logarithmic derivative in u of product_j (1-u*x**j)**(-bins[j]).
    coeffs = [[0] * (budget + 1) for _ in range(degree + 1)]
    coeffs[0][0] = 1
    for k in range(1, degree + 1):
        for t in range(1, k + 1):
            for j, population in enumerate(bins):
                if population:
                    shift = j * t
                    for cost in range(budget + 1 - shift):
                        coeffs[k][cost + shift] += population * coeffs[k - t][cost]
        if any(x % k for x in coeffs[k]):
            raise ValueError("nonintegral symmetric coefficient")
        coeffs[k] = [x // k for x in coeffs[k]]
    return sum(coeffs[degree])


def main():
    small_limit = (H - 1) // BASE**4
    flags = prime_flags(small_limit)
    tail = [p for p in range(13, 998) if flags[p]]
    expected = Fraction(H - 2, 43) * Fraction(9, 32) * (
        1 - sum(Fraction(1, p - 1) for p in tail))
    terms = 16 * (1 + len(tail))
    rough_min = (expected - terms * 22 * 10**9).__floor__() + 1
    print(f"tail_primes={len(tail)} error_terms={terms} rough_min={rough_min}")

    # For each q in bin j: 2**j <= (q / BASE)**WIDTH < 2**(j+1).
    scale = BASE**WIDTH
    bins = [0] * ((small_limit**WIDTH // scale).bit_length())
    for q in range(BASE + 1, small_limit + 1):
        if flags[q]:
            j = (q**WIDTH // scale).bit_length() - 1
            bins[j] += 1

    answers = {}
    for factors in (5, 4):
        budget = ((H**WIDTH - 1) // scale**factors).bit_length() - 1
        if factors == 4:
            # Upper edges certify that the whole multiset has product below H.
            budget -= factors
        value = multiset_count(bins, factors, budget)
        if power_sum_count(bins, factors, budget) != value:
            raise ValueError("independent recurrence disagrees")
        answers[factors] = value
        print(f"factors={factors} budget={budget} count={value}")
    print(f"P4_min={rough_min - answers[5]}")


if __name__ == "__main__":
    main()
