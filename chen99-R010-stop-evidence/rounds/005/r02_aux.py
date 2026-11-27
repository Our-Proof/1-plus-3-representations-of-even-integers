"""Bound valid smallest prime factors using exact residue tables and Bonferroni."""
from bisect import bisect_right
from math import gcd
import sys

from r02_conditioned import factor_pairs, prime_list, SIEVE_LIMIT


def residue_extrema(primes, z, edges, W, d, minimum):
    """Return the minimum or maximum population over unit classes modulo d, by row mod W."""
    phi = sum(gcd(i, d) == 1 for i in range(1, d))
    histogram = [[0] * d for _ in range(W)]
    extreme = [0] * W
    tied = [phi] * W
    pos = bisect_right(primes, z)
    rows = []
    for x in edges:
        while pos < len(primes) and primes[pos] <= x:
            a = primes[pos]
            pos += 1
            row, residue = a % W, a % d
            histogram[row][residue] += 1
            new_count = histogram[row][residue]
            if minimum and new_count == extreme[row] + 1:
                tied[row] -= 1
                if tied[row] == 0:
                    extreme[row] += 1
                    tied[row] = histogram[row].count(extreme[row])
            elif not minimum:
                extreme[row] = max(extreme[row], new_count)
        rows.append(extreme.copy())
    return rows


def bound(primes, table, z, W, aux, drop):
    """Allow up to drop exceptional auxiliary primes. W is prime and does not divide N."""
    edges = sorted(table)
    singles = [residue_extrema(primes, z, edges, W, q, True) for q in aux]
    pair_by_row = [[0] * W for _ in edges]
    pair_combined = [0] * len(edges)
    for j, q in enumerate(aux):
        for r in aux[:j]:
            by_row = residue_extrema(primes, z, edges, W, q*r, False)
            combined = residue_extrema(primes, z, edges, 1, q*r, False)
            for i in range(len(edges)):
                pair_combined[i] += combined[i][0]
                for row in range(1, W):
                    pair_by_row[i][row] += by_row[i][row]

    pos = bisect_right(primes, z)
    counts = [0] * W
    total = [0] * (drop + 1)
    for i, x in enumerate(edges):
        while pos < len(primes) and primes[pos] <= x:
            counts[primes[pos] % W] += 1
            pos += 1
        row_bounds = [[] for _ in total]
        first_order = [[] for _ in total]
        for row in range(1, W):
            hits = sorted(s[i][row] for s in singles)
            for k in range(len(total)):
                retained = sum(hits[:len(aux)-k])
                saving = max(0, retained - pair_by_row[i][row])
                row_bounds[k].append(counts[row] - saving)
                first_order[k].append(counts[row] - retained)
        for k in range(len(total)):
            separate = sum(row_bounds[k]) - min(row_bounds[k])
            joint = sum(first_order[k]) - min(first_order[k]) + pair_combined[i]
            total[k] += table[x] * min(separate, joint)
    return total


if __name__ == '__main__':
    W, max_q, drop = map(int, sys.argv[1:4])
    min_q = int(sys.argv[4]) if len(sys.argv) > 4 else 43
    H = int(sys.argv[5]) if len(sys.argv) > 5 else 399 * 10**16
    z = int(sys.argv[6]) if len(sys.argv) > 6 else 50000
    primes = prime_list(SIEVE_LIMIT)
    selected = [q for q in primes if min_q <= q <= max_q]
    assert W in primes and W < min_q <= max_q < z and drop <= len(selected)
    table = factor_pairs(H, z, primes)
    print(W, selected, drop, bound(primes, table, z, W, selected, drop))
