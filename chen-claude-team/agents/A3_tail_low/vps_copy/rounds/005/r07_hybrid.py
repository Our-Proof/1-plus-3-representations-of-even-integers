"""Full-window prime plus P2 certificate on every multiple of 23#."""

from bisect import bisect_right
from itertools import combinations
from math import prod

from r02_conditioned import factor_pairs, prime_list, SIEVE_LIMIT
from r07_p2 import A, B, MASS, Z, error, raw_upper
from r08_p2_fine import bounds


AUX = (29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89)
BASE = 223_092_870
# Small lower bounds rounded down by 1e12 for readable replay.
LOWER_TRILLIONS = (10794, 12077, 12015, 11870, 11795, 11762, 11705,
                   11633, 11575, 11558, 11511, 11483, 11470, 11433, 11411, 11380)


def ordinary_lower(primes, small, extra=0):
    sieve = [p for p in primes if small < p <= Z and p != extra]

    def node(d, phi, end, lower):
        value = MASS // phi - error(d) if lower else raw_upper(d, phi)
        for j in range(end):
            if lower and value <= 0:
                return 0
            p = sieve[j]
            divisor, totient = d*p, phi*(p-1)
            if not lower and MASS // totient <= error(divisor):
                break
            value -= node(divisor, totient, j, not lower)
        return max(0, value)

    return max(0, node(1, 1, len(sieve), True) - Z)


def local_extreme(primes, edges, d=1, minimum=False):
    # For minimum we only call this with a prime d; the only non-unit is 0.
    freq = [0]*d
    tied = d-1
    extreme = total = 0
    pos = bisect_right(primes, Z)
    for x, pairs in edges:
        while primes[pos] <= x:
            residue = primes[pos] % d
            pos += 1
            freq[residue] += 1
            value = freq[residue]
            if minimum:
                if value == extreme + 1:
                    tied -= 1
                    if not tied:
                        extreme += 1
                        tied = freq.count(extreme)
            elif value > extreme:
                extreme = value
        total += extreme * pairs
    return total


def check(primes, verify_lower):
    if verify_lower:
        for extra, rounded in zip((0, *AUX), LOWER_TRILLIONS):
            actual = ordinary_lower(primes, 23, extra)
            assert actual >= rounded * 10**12, (extra, actual)
            print(f"rough, extra {extra}: {actual}", flush=True)

    edges = sorted(factor_pairs(B, Z, primes).items())
    whole = local_extreme(primes, edges)
    singles = [local_extreme(primes, edges, p, True) for p in AUX]
    overlaps = [(i,j,local_extreme(primes, edges, AUX[i]*AUX[j]))
                for i,j in combinations(range(len(AUX)),2)]
    _, _, _, four, _ = next(bounds(Z,[B],primes))
    minimum = None
    feasible = 0
    for mask in range(1 << len(AUX)):
        divides = [i for i in range(len(AUX)) if (mask >> i) & 1]
        if BASE * prod(AUX[i] for i in divides) > B:
            continue
        feasible += 1
        upper = whole - sum(value for i,value in enumerate(singles) if not (mask >> i) & 1)
        upper += sum(value for i,j,value in overlaps if not (mask & ((1 << i) | (1 << j))))
        lower = max(LOWER_TRILLIONS[i+1] for i in [-1,*divides]) * 10**12
        margin = lower - upper - four
        if minimum is None or margin < minimum[0]:
            minimum = margin, mask, lower, upper
    assert minimum is not None and minimum[0] > 0
    print(f"triples without conditions {whole}, four {four}, masks {feasible}")
    print(f"least margin, mask, rough lower, conditioned triple upper: {minimum}")
    print(f"certified even integers {B//BASE - (A-1)//BASE}")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--upper-only", action="store_true",
                        help="use the embedded rounded lower bounds after a separate lower replay")
    args = parser.parse_args()
    check(prime_list(SIEVE_LIMIT), not args.upper_only)
