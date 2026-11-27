"""Prime plus P2 certificate on primorial residue classes in the low window."""

import argparse
from fractions import Fraction
from math import prod
from itertools import combinations

from r08_p2_fine import SIEVE_LIMIT, bounds, prime_list


A = 4 * 10**18
B = 401 * 10**16
Z = 40000
MASS = 95_650_000_000_000_000


def check_mass():
    x = A - 2
    k = x.bit_length() - 1
    # log 2 < .693148 by the atanh series at 1/3; the same tail bounds log(x/2^k).
    def upper_log_ratio(t):
        return 2 * (sum(t**j / j for j in range(1, 14, 2)) + t**15 / (15 * (1 - t*t)))

    log_two = upper_log_ratio(Fraction(1, 3))
    log_x = k * log_two + upper_log_ratio(Fraction(x - 2**k, x + 2**k))
    assert log_x < Fraction(4284, 100)
    assert x * (1/log_x + 1/log_x**2 + 2/log_x**3) - 100 >= MASS


def error(d):
    return 4_010_000_000 + 336_840_000 * (d - 1).bit_length()


def raw_upper(d, phi):
    bound = min((MASS + phi - 1) // phi + error(d), B // d + 1)
    lower_log_tenths = 420 - 7 * (d - 1).bit_length()
    if lower_log_tenths > 0:
        bound = min(bound, (20 * B) // (phi * lower_log_tenths) + 1)
    return bound


def rough_lower(primes, omitted):
    sieve = [p for p in primes if 2 < p <= Z and p not in omitted]

    def upper(d, phi, end):
        bound = raw_upper(d, phi)
        for j in range(end):
            p = sieve[j]
            if MASS // (phi * (p - 1)) <= error(d * p):
                break
            bound -= lower(d * p, phi * (p - 1), j)
        return bound

    def lower(d, phi, end):
        bound = MASS // phi - error(d)
        for j in range(end):
            if bound <= 0:
                return 0
            p = sieve[j]
            bound -= upper(d * p, phi * (p - 1), j)
        return max(0, bound)

    def selberg_upper(d, end):
        # Square (1-c times the number of eliminated events), keeping one
        # linear coefficient for up to 24 sieving primes and optimizing c.
        original = raw_upper(d, d - 1)
        best = original
        singles = 0
        pairs_twice = 0
        for j, p in enumerate(sieve[:min(24, end)]):
            dp = d * p
            phi = (d - 1) * (p - 1)
            single = MASS // phi - error(dp)
            if single <= 0:
                break
            singles += single
            for q in sieve[:j]:
                pairs_twice += 2 * raw_upper(dp * q, phi * (q - 1))
            saving = singles**2 // (singles + pairs_twice)
            best = min(best, original - saving)
        return best

    total = MASS - error(1)
    improved = 0
    for i, p in enumerate(sieve):
        recursive = upper(p, p - 1, i)
        quadratic = selberg_upper(p, i)
        improved += max(0, recursive - quadratic)
        total -= min(recursive, quadratic)
    return total - Z, improved


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--extra", type=int, nargs="+", default=[31, 37, 41, 43],
                        help="certify separate classes, each with one of these primes alongside 29#")
    args = parser.parse_args()
    check_mass()
    primes = prime_list(SIEVE_LIMIT)
    _, _, three, four, bad = next(bounds(Z, [B], primes))
    print(f"three {three}, four {four}, total {bad}", flush=True)
    base = {p for p in primes if p <= 29}
    good = []
    for extra in sorted(set(args.extra)):
        assert 29 < extra <= Z and extra in primes
        omitted = base | {extra}
        modulus = prod(omitted)
        count = B // modulus - (A - 1) // modulus
        lower, saving = rough_lower(primes, omitted)
        print(f"q {extra}, modulus {modulus}, targets {count}, rough {lower}, "
              f"quadratic gain {saving}, P2 lower {lower - bad}", flush=True)
        if lower > bad:
            good.append(extra)
    union = 0
    for size in range(1, len(good) + 1):
        for group in combinations(good, size):
            modulus = prod(base) * prod(group)
            union += (-1)**(size - 1) * (B // modulus - (A - 1) // modulus)
    print(f"distinct certified targets {union}", flush=True)
