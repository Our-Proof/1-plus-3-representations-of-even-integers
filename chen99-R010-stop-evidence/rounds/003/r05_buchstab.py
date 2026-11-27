"""Exact Buchstab audit for H=3e18 and odd sieving primes up to 3000."""
from math import isqrt

WIDTH = 3 * 10**18
MASS = (WIDTH - 2) // 43
PRIMES = [p for p in range(3, 3001, 2)
          if all(p % d for d in range(3, isqrt(p) + 1, 2))]


def intersection_bound(d, phi, lower):
    log2_ceiling = (d - 1).bit_length()
    error = 8_020_000_000 + 673_680_000 * log2_ceiling
    if lower:
        return max(0, MASS // phi - error)
    return (MASS + phi - 1) // phi + error


def sifted_bound(d, phi, primes_left, lower):
    remaining = intersection_bound(d, phi, lower)
    for index in range(primes_left):
        if lower and remaining <= 0:
            return 0
        p = PRIMES[index]
        child = d * p
        child_phi = phi * (p - 1)
        if not lower and intersection_bound(child, child_phi, True) == 0:
            # All later unsifted intersection lower bounds are zero too.
            break
        remaining -= sifted_bound(child, child_phi, index, not lower)
    return max(0, remaining)


if __name__ == "__main__":
    lower = sifted_bound(1, 1, len(PRIMES), True)
    print("lower bound on 3000-rough witnesses", lower)
    print("P3 lower after subtracting the round-3 grid bound",
          lower - 1_707_564_910_042_626)
