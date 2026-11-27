"""Independent checks for the 41-primorial class in the low window."""
from decimal import Decimal, localcontext
from math import isqrt, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "003"))
import r05_buchstab
from r08_p2_fine import bounds, prime_list, SIEVE_LIMIT

H = 399 * 10**16
UPPER = 401 * 10**16
LOWER = 4 * 10**18
J = 95_188_759_574_332_276


def integral_lower():
    with localcontext() as ctx:
        ctx.prec = 70
        left = UPPER - H
        total = 0
        for j in range(1, 33):
            right = UPPER - H + j*(H-2)//32
            # Decimal.ln returns correctly rounded, and next_plus is an upper bound.
            denom = Decimal(right).ln().next_plus()
            total += int((Decimal(right-left)/denom).next_minus())
            left = right
        return total


def local_interval(d, phi, lower):
    e = 4_300_000_000 + 376_250_000*(d - 1).bit_length()
    return max(0, J//phi-e) if lower else (J+phi-1)//phi+e


if __name__ == "__main__":
    assert (2_003_000_000**2 > UPPER and 142_000_000**2 > UPPER-H)
    assert integral_lower() > J
    primes = prime_list(SIEVE_LIMIT)
    r05_buchstab.PRIMES = [p for p in primes if 41 < p <= 50_000]
    r05_buchstab.intersection_bound = local_interval
    lower = r05_buchstab.sifted_bound(1, 1, len(r05_buchstab.PRIMES), True)
    row = next(bounds(50_000, [H], primes))
    _, _, b3, b4, upper = row
    q = prod(p for p in primes if p <= 41)
    k0 = -(-LOWER//q)
    k1 = UPPER//q
    print("J, independent right sum", J, integral_lower())
    print("rough lower, B3, B4, P2 lower", lower, b3, b4, lower-upper)
    print("primorial, first, last, count", q, k0*q, k1*q, k1-k0+1)
