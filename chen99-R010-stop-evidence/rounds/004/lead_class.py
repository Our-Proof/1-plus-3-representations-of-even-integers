"""Count rough prime shifts when a primorial divides N, in the low-end window."""
from math import isqrt, prod
from fractions import Fraction

LEFT = 4 * 10**18
RIGHT = 401 * 10**16
WIDTH = 399 * 10**16


def log_upper(n):
    """Rational upper bound via the atanh series after binary reduction."""
    k = n.bit_length() - 1
    r = Fraction(n - (1 << k), n + (1 << k))
    series = sum(r**j / j for j in (1, 3, 5, 7, 9))
    return k * Fraction(693148, 1000000) + 2 * (series + r**11 / (11 * (1 - r*r)))


def integral_floor():
    # The same relative offsets apply to every actual N. Log increases with N.
    edges = [RIGHT - WIDTH + (WIDTH - 2) * j // 32 for j in range(33)]
    return sum(int((b - a) / log_upper(b)) for a, b in zip(edges, edges[1:]))


def prime_list(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((limit - p*p)//p + 1)
    return [p for p in range(2, limit + 1) if flags[p]]


def count(cutoff, skipped, budget):
    moduli = [p for p in prime_list(cutoff) if p > 2 and p not in skipped]

    def directed(d, phi, end, low):
        # The two endpoints together have AP error <= 2.15e9*(2+.25 log d).
        def error(m):
            return 4_300_000_000 + 376_250_000 * (m - 1).bit_length()

        if low:
            total = budget // phi - error(d)
        else:
            total = (budget + phi - 1) // phi + error(d)
        for i in range(end):
            if low and total <= 0:
                break
            p = moduli[i]
            new_phi = phi * (p - 1)
            if not low and budget // new_phi <= error(d*p):
                break
            total -= directed(d*p, new_phi, i, not low)
        return max(0, total)

    return directed(1, 1, len(moduli), True)


if __name__ == "__main__":
    budget = integral_floor()
    cutoff = 50000
    skipped = prime_list(41)
    modulus = prod(skipped)
    total = count(cutoff, skipped, budget)
    print("width, cutoff, divisor, J0, rough lower =", WIDTH, cutoff, modulus, budget, total)
    first = ((LEFT + modulus - 1) // modulus) * modulus
    last = RIGHT // modulus * modulus
    print("first, last, number =", first, last, (last-first)//modulus+1)
