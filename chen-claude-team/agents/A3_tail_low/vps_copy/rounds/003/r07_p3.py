"""Recheck the Buchstab bounds and the (H,z)=(3e18,3000) multiset cell."""

from math import factorial

from r08_grid import SIEVE_LIMIT, pi_upper, prime_list


HEIGHT = 3 * 10**18
CUTOFF = 3000
MASS = (HEIGHT - 2) // 43


def error(modulus):
    return 8_020_000_000 + 673_680_000 * (modulus - 1).bit_length()


def sieve_bound(primes, end, modulus, totient, lower):
    quotient, remainder = divmod(MASS, totient)
    if lower:
        bound = quotient - error(modulus)
    else:
        bound = quotient + bool(remainder) + error(modulus)

    for index in range(end):
        if lower and bound <= 0:
            return 0
        prime = primes[index]
        new_modulus = modulus * prime
        new_totient = totient * (prime - 1)
        if not lower and MASS // new_totient <= error(new_modulus):
            break
        bound -= sieve_bound(primes, index, new_modulus, new_totient, not lower)
    return max(0, bound)


def bad_multisets(primes, factors):
    # Reuse only the certified integer prime-count upper function from route 08.
    maximum_prime = (HEIGHT - 1) // CUTOFF**3
    previous = pi_upper(CUTOFF, primes)
    populations = []
    numerator, denominator = 1, 1
    while CUTOFF**factors * numerator < HEIGHT * denominator:
        numerator *= 65
        denominator *= 64
        endpoint = min(maximum_prime, (CUTOFF * numerator - 1) // denominator)
        total = max(previous, pi_upper(endpoint, primes))
        populations.append(total - previous)
        previous = total

    # Burnside cycle indices on four or five labelled slots. Each coefficient
    # and their sum, before division by k!, are smaller than one digit.
    base = 1 << 160
    assert factorial(factors) * maximum_prime**factors < base - 1
    ring = base**len(populations)
    powers = [0] + [
        sum(c << (160 * j * cycle) for j, c in enumerate(populations) if j * cycle < len(populations))
        for cycle in range(1, factors + 1)
    ]
    p, q, r, s = powers[1:5]
    if factors == 4:
        polynomial = p**4 + 6*p*p*q + 3*q*q + 8*p*r + 6*s
    else:
        polynomial = p**5 + 10*p**3*q + 15*p*q*q + 20*p*p*r + 20*q*r + 30*p*s + 24*powers[5]
    summed = (polynomial % ring) % (base - 1)
    quotient, remainder = divmod(summed, factorial(factors))
    assert remainder == 0
    return quotient


if __name__ == "__main__":
    primes = prime_list(SIEVE_LIMIT)
    small = [p for p in primes if 2 < p <= CUTOFF]
    lower = sieve_bound(small, len(small), 1, 1, True)
    fourth, fifth = (bad_multisets(primes, k) for k in (4, 5))
    print(f"rough lower {lower}, four upper {fourth}, five upper {fifth}")
    print(f"P3 lower {lower - fourth - fifth}")
    assert lower == 2_038_522_722_499_516
    assert fourth + fifth == 1_707_564_910_042_626
