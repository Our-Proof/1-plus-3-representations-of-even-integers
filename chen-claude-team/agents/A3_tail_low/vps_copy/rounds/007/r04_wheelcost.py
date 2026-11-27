"""Four-term Bonferroni cap for removing new residue classes."""
import csv
from math import comb, isqrt, prod
from pathlib import Path

wheel = (3, 5, 7, 11, 13)
W = prod(wheel)
M = 3906931112337801543
scale = 1 << 100
primes = [n for n in range(17, 5001) if all(n % t for t in range(2, isqrt(n) + 1))]
lower = [scale, 0, 0, 0, 0]
upper = lower.copy()
for prime in primes:
    for j in range(4, 0, -1):
        lower[j] += lower[j - 1] // prime
        upper[j] += (upper[j - 1] + prime - 1) // prime
b_upper = sum(upper[::2]) - sum(lower[1::2])
edge_error = sum(comb(len(primes), j) for j in range(5))
rows = list(csv.DictReader(Path(__file__).with_name("r02_actual.tsv").open(), delimiter="\t"))
assert len(rows) == 32 and b_upper * 100000 < 35144 * scale
for count, q0 in ((1, 60), (4, 244)):
    margins = []
    for row in rows:
        d = int(row["D"])
        gap = int(row["true_W_survivors_lower_H_A_minus_40000_z30000"]) - int(row["certified_rough_lower_full"])
        h = prod(p - (1 if d % p == 0 else 2) for p in wheel)
        den = 2 * W * (q0 - 1) * scale
        cost = h * edge_error + (h * M * b_upper + den - 1) // den
        margins.append((gap - count * cost, d))
    print(count, q0, edge_error, min(margins))
    assert min(margins)[0] > 0
