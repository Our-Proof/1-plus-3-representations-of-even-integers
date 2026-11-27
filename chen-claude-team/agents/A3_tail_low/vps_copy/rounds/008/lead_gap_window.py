"""Certify local Chen density from a bound on consecutive prime gaps."""
from math import isqrt

MAX_GAP = 1724
SLOTS = MAX_GAP // 2
ANCHORS = 6


def allowed_offsets(length):
    """Bit j denotes that 3+2j is a prime or an unordered product of two primes."""
    top = 3 + 2 * (length - 1)
    sieve = bytearray([1]) * (top + 1)
    sieve[0:2] = bytes(2)
    for p in range(2, isqrt(top) + 1):
        if sieve[p]:
            count = (top - p*p) // p + 1
            sieve[p*p::p] = bytes(count)
    primes = [p for p in range(3, top + 1, 2) if sieve[p]]
    good = sieve.copy()
    for i, p in enumerate(primes):
        if p*p > top:
            break
        for j in range(i, len(primes)):
            product = p * primes[j]
            if product > top:
                break
            good[product] = 1
    return sum(1 << j for j in range(length) if good[3 + 2*j])


def certify_prefixes(bits):
    """Explore all preceding gap histories until already enough points are covered."""
    shifted = [bits >> gap for gap in range((ANCHORS - 1) * SLOTS + 1)]
    visited = [0] * ANCHORS

    def visit(uncovered, distance, remaining, ceiling):
        visited[remaining] += 1
        if remaining == 0:
            raise AssertionError((distance, uncovered.bit_count(), ceiling))
        for gap in range(1, SLOTS + 1):
            residual = uncovered & ~shifted[distance + gap]
            if residual.bit_count() > ceiling:
                visit(residual, distance + gap, remaining - 1, ceiling)

    for length in range(1, SLOTS + 1):
        uncovered = ((1 << length) - 1) & ~bits
        # For a nonempty prefix this proves 5*covered >= 4*length + 1.
        ceiling = (length - 1) // 5
        if uncovered.bit_count() > ceiling:
            visit(uncovered, 0, ANCHORS - 1, ceiling)
    return visited


def boundary_deficit(bits):
    """Return the greatest 4n-5s on any subinterval, using only the nearest two primes."""
    highest = 0
    for gap in range(1, SLOTS + 1):
        union = bits | (bits >> gap)
        loss = 0
        for index in range(SLOTS):
            covered = (union >> index) & 1
            loss = max(0, loss + 4 - 5*covered)
            highest = max(highest, loss)
    return highest


if __name__ == '__main__':
    bits = allowed_offsets(ANCHORS * SLOTS)
    print('visited by remaining anchors:', certify_prefixes(bits), flush=True)
    print('boundary deficit in fifths:', boundary_deficit(bits), flush=True)
    first = (1 << SLOTS) - 1
    assert (~(bits | bits >> 1 | bits >> 2)) & first == 0
    from math import gcd
    obstacles = [3+2*j for j in range(SLOTS) if not bits & (1 << j) and gcd(3+2*j,210)==1]
    assert obstacles == [1331, 1573]
    print('potential P2 exceptions for multiples of 210:', obstacles)
