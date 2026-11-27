"""Upper-bound the count of all rough remainders with three or more factors."""

import sys
from bisect import bisect_right
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "003"))
from r08_grid import DEN, NUM, SIEVE_LIMIT, power_sum_prefixes, prime_list, tail_bounds

def pi_lower(x, primes):
    if x <= SIEVE_LIMIT:
        return bisect_right(primes, x)
    k = x.bit_length() - 1
    a = Fraction(x - 2**k, x + 2**k)
    log_upper = k * Fraction(693148, 10**6)
    log_upper += 2 * sum(a**j / j for j in (1, 3, 5, 7, 9))
    log_upper += 2 * a**11 / (11 * (1 - a**2))
    return int(x / (log_upper - Fraction(1, 2)))


def triple_lower(H, z, primes):
    # Every accepted actual multiset costs no more than its virtual representative.
    cumulative = pi_lower(z, primes)
    qmax = (H - 1) // z**2
    numerator, denominator = z, 1
    left, right = z**3, H
    bins = []
    while left < right:
        numerator *= NUM
        denominator *= DEN
        last_q = min((numerator - 1) // denominator, qmax)
        next_total = max(cumulative, pi_lower(last_q, primes))
        bins.append(next_total - cumulative)
        cumulative = next_total
        left *= NUM
        right *= DEN
    # Since we used lower counts, the upper edges give a sufficient condition.
    return power_sum_prefixes(bins, 3)[3][len(bins) - 1 - 3]


if __name__ == "__main__":
    H = 3 * 10**18
    primes = prime_list(SIEVE_LIMIT)
    print("H z Q B3 B4 B5 total", flush=True)
    for z in (20000, 30000, 10000, 50000, 80000, 100000):
        for row in tail_bounds(z, [H], primes, (3, 4, 5)):
            print(*row, flush=True)
    for z in (20000, 30000):
        print(f"B3_lower z={z} value={triple_lower(H, z, primes)}", flush=True)
