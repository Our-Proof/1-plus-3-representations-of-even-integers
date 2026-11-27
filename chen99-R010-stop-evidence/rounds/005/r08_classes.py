"""Count upper-bound triples with a local prime-complement condition."""

from bisect import bisect_right
from fractions import Fraction
from itertools import combinations_with_replacement
from math import factorial, gcd, isqrt, prod
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(root / "003"), str(root / "004")]
from r08_grid import prime_list, SIEVE_LIMIT
from r08_p2_fine import DIGIT, encoded_power


def bins_for(H, z, W, primes, d):
    units = [r for r in range(W) if gcd(r, W) == 1]
    phi = len(units)
    classes = {r: [] for r in units}
    for p in primes:
        if p % W in classes:
            classes[p % W].append(p)
    initial = {r: bisect_right(classes[r], z) for r in units}
    qmax = (H - 1) // z**2
    assert W in (3, 5, 7, 15, 21, 35, 105) and qmax <= 10**12
    previous = 0
    u = v = 1
    bins = []
    while z**3 * u < H * v:
        u *= d + 1
        v *= d
        x = min((z * u - 1) // v, qmax)
        if x <= SIEVE_LIMIT:
            upper = max(bisect_right(classes[r], x) - initial[r] for r in units)
        else:
            # Finite BMOR 1.9 for W and for 1; Dusart 6.9 bounds pi(x).
            k = x.bit_length() - 1
            a = Fraction(x - 2**k, x + 2**k)
            loglo = k * Fraction(693147, 10**6) + 2 * sum(a**j / j for j in (1, 3, 5, 7, 9))
            pi_bound = x / (loglo - Fraction(11, 10))
            E = Fraction(2734, 1000) * (isqrt(x) + 1) / loglo
            upper = int((pi_bound + E) / phi + E) - min(initial.values())
        count = max(previous, upper)
        bins.append(count - previous)
        previous = count
    return units, bins


def triple_bounds(H, z, W, primes, d=128):
    units, bins = bins_for(H, z, W, primes, d)
    phi = len(units)
    if 6 * (phi * sum(bins) + 1)**3 >= DIGIT - 1:
        raise ValueError("digit carry")
    J = len(bins) - 1
    modulus = DIGIT**(J + 1)
    P1, P2, P3 = (encoded_power(bins, j, J) for j in (1, 2, 3))
    def coefficient_sum(packed):
        return packed % modulus % (DIGIT - 1)
    cycles = (coefficient_sum((P1 * P1 % modulus) * P1),
              coefficient_sum(P1 * P2), coefficient_sum(P3))
    result = {}
    for n in range(W):
        g = sum(gcd(n - r, W) == 1 for r in units)
        cubes = sum(gcd(n - pow(r, 3, W), W) == 1 for r in units)
        total = phi**2 * g * cycles[0] + 3 * phi * g * cycles[1] + 2 * cubes * cycles[2]
        assert total % factorial(3) == 0
        result[n] = total // factorial(3)
    return result


def small_test(primes):
    H, z = 150**3, 100
    primes_used = [p for p in primes if z < p <= (H - 1) // z**2]
    for W in (3, 5, 7, 15, 21, 35, 105):
        residues = [0] * W
        for triple in combinations_with_replacement(primes_used, 3):
            m = prod(triple)
            if m < H:
                residues[m % W] += 1
        exact = [sum(c for r, c in enumerate(residues) if gcd(n - r, W) == 1) for n in range(W)]
        bounds = triple_bounds(H, z, W, primes)
        assert all(bounds[n] >= value for n, value in enumerate(exact))
    print("small integer tests passed for 7 moduli", flush=True)


if __name__ == "__main__":
    primes = prime_list(SIEVE_LIMIT)
    small_test(primes)
    for H, z in ((399 * 10**16, 50000), (3 * 10**18, 3000)):
        for W in (3, 5, 7, 15, 21, 35, 105):
            values = triple_bounds(H, z, W, primes)
            strata = {}
            for n, bound in values.items():
                D = gcd(n, W)
                strata[D] = max(strata.get(D, 0), bound)
            print(H, z, W, sorted(strata.items()), flush=True)
