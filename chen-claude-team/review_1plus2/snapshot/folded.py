"""Signed Rosser coefficients grouped by the conductor on a small prime set."""

from bisect import bisect_left, bisect_right
from fractions import Fraction as Q
from functools import cache
from math import isqrt

from bounds import SCALE, ceil_div
from finite import floor_exp


def small_prime_block(primes, step, cutoff, largest):
    ends = [1]
    while ends[-1] < largest:
        assert len(ends) <= cutoff
        ends.append(floor_exp(len(ends) * step))
    block = tuple((p, bisect_left(ends, p)) for p in primes[:bisect_right(primes, ends[-1])])
    return len(ends) - 1, block


def product_threshold(costs, side):
    used = 0
    threshold = 0
    for j in reversed(costs):
        required = 3 * j + 1 if side == 0 else j
        threshold = max(threshold, used + required)
        used += j
        side ^= 1
    return threshold


@cache
def head_data(block):
    mods, phis, degrees, signs = [1], [1], [0], [1]
    upper, lower = [0], [0]
    for mask in range(1, 1 << len(block)):
        index = mask.bit_length() - 1
        p, cost = block[index]
        rest = mask ^ (1 << index)
        mods.append(p * mods[rest])
        phis.append((p - 1) * phis[rest])
        degrees.append(cost + degrees[rest])
        signs.append(-signs[rest])
        upper.append(max(3 * cost + 1, cost + lower[rest]))
        lower.append(cost + upper[rest])
    return mods, phis, degrees, signs, (upper, lower)


def inverse_power(modulus, sigma):
    if sigma == 0:
        return SCALE
    if sigma == 1:
        return ceil_div(SCALE, modulus)
    assert sigma in (Q(1, 4), Q(1, 2), Q(3, 4))
    divisor = modulus**sigma.numerator
    power = sigma.denominator
    scaled = SCALE**power
    root = isqrt(scaled // divisor)
    if power == 4:
        root = isqrt(root)
    return root + int(root**power * divisor < scaled)


@cache
def primitive_factors(block):
    factors = [(1, 1)]
    for p, _ in block:
        factors += [(count * (p - 2), spacing * (2 * p - 3)) for count, spacing in factors]
    return factors


def primitive_power(modulus, phi, count, spacing, sigma):
    """Round up the product of the primitive diagonal and spacing powers."""
    k, power = sigma.numerator, sigma.denominator
    scaled = SCALE**power * count**(power - k) * spacing**k
    divisor = phi**power * modulus**k
    if power == 1:
        return ceil_div(scaled, divisor)
    assert power in (2, 4)
    root = isqrt(scaled // divisor)
    if power == 4:
        root = isqrt(root)
    return root + int(root**power * divisor < scaled)


@cache
def head_profiles(block, sigma, side, primitive=False):
    """All-prime masses, which bound the discounted masses after any deletions."""
    mods, phis, degrees, signs, thresholds = head_data(block)
    denominator = phis[-1]
    if primitive:
        weights = [phi * primitive_power(d, phi, count, spacing, sigma)
                   for d, phi, (count, spacing) in zip(mods, phis, primitive_factors(block))]
    else:
        weights = [phi * inverse_power(d, sigma) for d, phi in zip(mods, phis)]
    changes = [[] for _ in range(max(thresholds[side]) + 1)]
    for mask, threshold in enumerate(thresholds[side]):
        changes[threshold].append(mask)
    signed = [0] * len(mods)
    mass = moment = 0
    profile = []
    for admitted in changes:
        for c in admitted:
            coefficient = signs[c] * (denominator // phis[c])
            u = c
            while True:
                old = signed[u]
                signed[u] += coefficient
                increment = (abs(signed[u]) - abs(old)) * weights[u]
                mass += increment
                moment += increment * degrees[u]
                if not u:
                    break
                u = (u - 1) & c
        nonprincipal = mass - abs(signed[0]) * weights[0]
        profile.append(tuple(ceil_div(x, denominator) for x in (mass, moment, nonprincipal)))
    return profile


def folded_seeds(block, cap, sigma, primitive=False):
    profiles = [head_profiles(block, sigma, side, primitive) for side in (0, 1)]
    seeds = [[row[min(k, len(row) - 1)] for k in range(cap + 1)] for row in profiles]
    base = [[mass for mass, _, _ in row] for row in seeds]
    degrees = [[moment for _, moment, _ in row] for row in seeds]
    mass, _, nonprincipal = seeds[0][cap]
    return base, degrees, mass - nonprincipal
