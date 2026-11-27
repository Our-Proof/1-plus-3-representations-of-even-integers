"""Six-state union from prime 3 to T, with support (3/25)T^(k/16)."""
from argparse import ArgumentParser
parser=ArgumentParser()
parser.add_argument("T",type=int)
parser.add_argument("k",type=int)
a=parser.parse_args()
from decimal import Decimal as D, getcontext
from math import comb, isqrt

getcontext().prec = 65
T = a.T
width = 128
u = D(a.k) / 16
log_D = u * D(T).ln()
log_H = log_D + (D(3) / 25).ln()


def certain_ceil(x):
    n = int(x.to_integral_value(rounding='ROUND_CEILING'))
    assert D('1e-42') < n - x < 1 - D('1e-42')
    return n


J = certain_ceil(100 * log_H)
max_label = int(100 * D(T).ln())
# exp(b/100) is computed with 65-digit correctly rounded decimal exp.
limits = [certain_ceil((D(b) / 100).exp()) for b in range(1, max_label + 2)]
size = (T + 1) // 2
is_prime = bytearray([1]) * size
for p in range(3, isqrt(T) + 1, 2):
    if is_prime[p // 2]:
        start = p * p // 2
        is_prime[start::p] = bytes((size - 1 - start) // p + 1)
blocks = []
label = 0
small_product = 1
K = 0
for i in range(1, size):
    if not is_prime[i]:
        continue
    p = 2 * i + 1
    while p >= limits[label]:
        label += 1
    if not blocks or label != blocks[-1][0]:
        blocks.append([label, p, 0])
    blocks[-1][2] += 1
    if (25 * small_product * p) ** 16 < 3**16 * T**a.k:
        small_product *= p
        K += 1

# Each label-truncated surviving subset has at most floor((J-1)/b_min)
# primes. Its true log product is < (J+floor((J-1)/b_min))/100, and
# distinct subsets give distinct integers. The sum of all coefficients
# at any completed block is thus less than 2^128. This is also true
# for any fixed choice of appended primes from the current block.
assert (J + (J - 1) // blocks[0][0]) / D(100) < width * D(2).ln()
full_mask = (1 << (width * J)) - 1
states = [0, 0, 0, 0, 1, 0]
for b, p, count in reversed(blocks):
    c = certain_ceil(100 * (log_D - 3 * D(p).ln()))
    low_mask = (1 << (width * min(J, max(0, c)))) - 1
    shift = width * b
    sums = states[:]
    term = states
    for j in range(1, min(K, count, (J - 1) // b) + 1):
        ue, uo, le, lo, be, bo = term
        term = [uo + (bo & ~low_mask), ue & low_mask, lo & low_mask,
                le + (be & ~low_mask), bo & low_mask, be & low_mask]
        term = [(s << shift) & full_mask for s in term]
        if not any(term):
            break
        coefficient = comb(count, j)
        sums = [a + coefficient * t for a, t in zip(sums, term)]
    states = sums

# Evaluation at v=1 is equivalent to reduction modulo 2^128-1.
count = sum(states) % ((1 << width) - 1)
print('prime count, blocks, K, J:', sum(x[2] for x in blocks), len(blocks), K, J)
print('accepted support union bound:', count)
print("log(A/(kappa D0))",D(count).ln()-log_H)
