"""Finite Selberg conversion ledger on the first cell after Goldbach verification."""

from bisect import bisect_right
from dataclasses import replace
from fractions import Fraction as Q
from math import isqrt, prod

from bounds import I, SCALE, as_text, exp, exp_times
from conversion import missing_factor
from finite import EXACT_LOG, floor_exp, odd_primes
from ordinary import PrimeGrid, budgets, fixed
from spectral import RAMP, families, harmonics, product_profiles, root_scaled, smoothed_mass, spectral_integral


def squarefree_table(primes, limit):
    least = list(range(limit + 1))
    for p in primes[:bisect_right(primes, isqrt(limit))]:
        for n in range(p * p, limit + 1, 2 * p):
            if least[n] == n:
                least[n] = p
    factors = [None] * (limit + 1)
    factors[1] = ()
    weight = [I(0)] * (limit + 1)
    weight[1] = I(1)
    prefix = [I(0), I(1)]
    for n in range(2, limit + 1):
        if n % 2:
            p = least[n]
            rest = n // p
            if rest % p and factors[rest] is not None:
                factors[n] = (p,) + factors[rest]
                weight[n] = weight[rest] / (p - 2)
        prefix.append(prefix[-1] + weight[n])
    return factors, prefix


def divisor_list(factors):
    divisors = [1]
    for p in factors:
        divisors += [p * d for d in divisors]
    return divisors


def lcm_moments(factors, prefix, R):
    """Bound the three moments of absolute Selberg pairs using their gcd."""
    half, full = [0] * (R + 1), [0] * (R + 1)
    count = 0
    roots = {}
    for d, factors_d in enumerate(factors[:R + 1]):
        if factors_d is None:
            continue
        multiplier = prod(Q(p - 1, p - 2) for p in factors_d)
        lam = min(SCALE, (I(multiplier) * prefix[R // d] / prefix[R]).hi)
        count += lam
        w_half = (fixed(lam) / fixed(isqrt(SCALE**2 * d))).hi
        w_full = (fixed(lam) / d).hi
        for divisor in divisor_list(factors_d):
            half[divisor] += w_half
            full[divisor] += w_full
    half_moment, full_moment = I(0), I(0)
    for d in range(1, R + 1):
        if half[d] == 0:
            continue
        factors_d = factors[d]
        for p in factors_d:
            if p not in roots:
                roots[p] = root_scaled(SCALE**2 * p) - 1
        half_moment += prod(roots[p] for p in factors_d) * fixed(half[d]) * fixed(half[d])
        full_moment += I(prod(p - 1 for p in factors_d)) * fixed(full[d]) * fixed(full[d])
    return (fixed(count) * fixed(count) - 1).upper(), (half_moment - 1).upper(), (full_moment - 1).upper()


def main():
    assert __debug__
    a, b, h = Q('42.83'), Q(43), Q(1, 16)
    primes = odd_primes(floor_exp(Q(EXACT_LOG)))
    grid = PrimeGrid(primes, h)
    ordinary = next(budgets(primes, a, b, h, (Q('.093'),), (Q('.313'),), grid=grid))
    cell = ordinary.cell
    regions = families(cell, (Q('.54'), Q('.8')))
    profiles = tuple(product_profiles(primes, cell, grid, 4))
    endpoints = tuple(map(Q, ('.42', '.44', '.46', '.48', '.50')))
    radii = [(int(theta * a / (2 * h)), theta) for theta in endpoints]
    factors, prefix = squarefree_table(primes, floor_exp(radii[-1][0] * h))
    v = Q(ordinary.volume_lower.lo, SCALE)
    omitted_small = missing_factor(primes, replace(cell, z=0), cell.z)
    profile_fee = sum(p.coefficient * p.scale for p in profiles)
    print(f'[{a}, {b}] ordinary budget >= {as_text(ordinary.clearance)}', flush=True)
    for j, theta in radii:
        assert cell.z <= j and j * h < cell.y * h - RAMP
        R = floor_exp(j * h)
        omitted_large = missing_factor(primes, cell, j)
        mass = smoothed_mass(cell, regions, j, profiles)
        principal = (mass * omitted_large / (prefix[R] * v)).upper()
        count0, count_half, count1 = lcm_moments(factors, prefix, R)
        combined = I(0)
        for f in regions:
            qmass = harmonics(f.q_lo, f.q_hi)
            rmass = harmonics(f.r_lo, f.r_hi)
            scale_half = (exp(f.q_hi / 2) + exp(f.r_hi / 2)) / Q('1.4142')
            scale1 = exp((f.q_hi + f.r_hi) / 2) / 2
            support = count0 + scale_half * count_half + scale1 * count1
            integral = spectral_integral(b, f.s_lo, f.s_hi, support, support * (2 * j * h))
            combined += f.factor * root_scaled(qmass.hi * rmass.hi) * integral
        bound = (combined * omitted_small * omitted_large * omitted_large).hi
        remainder = exp_times(Q(bound, SCALE) * 2 * a * profile_fee / v, -a / 2)
        endpoint = exp_times(2 * b / v, j * h - a)
        room = ordinary.clearance - principal - endpoint
        print(f'level={float(theta):.2f} R={R} main<={as_text(principal, True)} '
              f'room>={as_text(room)} remainder<={as_text(remainder, True)} '
              f'net>={as_text(room - remainder)}', flush=True)


if __name__ == '__main__':
    main()
