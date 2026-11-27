"""Enumerate a finite Rosser support and combine all squarefree conductors."""

from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, isqrt

from bounds import I, SCALE, Interval, ceil_div, exp
from finite import floor_exp, odd_primes


@dataclass(frozen=True)
class ConductorBand:
    lo: Q
    hi: Q
    mass: Interval
    diagonal_mass: Interval
    spacing_mass: Interval


@dataclass(frozen=True)
class LargeSieveBand:
    band: ConductorBand
    common_divisor: int
    weight_per_modulus: Interval


@dataclass(frozen=True)
class ConductorSupport:
    primes: tuple[int, ...]
    bands: tuple[ConductorBand, ...]
    support_count: int
    averaged_bands: tuple[tuple[LargeSieveBand, ...], ...] = ()


def conductor_bin(f):
    base = 1 << (f.bit_length() - 1)
    return base, 8 * f // base


def band_edges(base, part):
    return Q(part * base, 8), Q((part + 1) * base, 8)


def admissible_weight_cap(primes):
    """Bound the absolute signed extension sum of any accepted modulus."""
    mass = Q(sum(ceil_div(SCALE, p - 1) for p in primes), SCALE)
    if mass <= 2:
        return SCALE
    if mass <= 3:
        return I(1 - mass + mass**2 / 2).hi
    return exp(mass).hi


def transferred_conductor_bands(primes, supports, signed, factors, visit):
    """Bound the mass in each band after any deletion of sieve primes."""
    backwards = {}
    for _, divisors in visit():
        modulus = divisors[-1][0]
        value = signed[modulus]
        upper = max(-value, value + supports)
        for f, _, _, _ in divisors:
            if f == 1:
                continue
            removed = modulus // f
            discount_phi, discount_num, _ = factors[removed]
            contribution = ceil_div(upper * discount_num, discount_phi)
            backwards[f] = backwards.get(f, 0) + contribution

    cap = admissible_weight_cap(primes)
    groups = {}
    for f, value in backwards.items():
        phi, count, spacing = factors[f]
        upper = min(value * phi, cap)
        common = gcd(f, 3 * 5 * 7 * 11)
        parts = groups.setdefault(conductor_bin(f), {})
        totals = parts.setdefault(common, [0] * 4)
        totals[0] += upper
        totals[1] += ceil_div(upper * count, phi)
        totals[2] += ceil_div(upper * spacing, phi * f)
        totals[3] = max(totals[3], ceil_div(upper, f))

    result = []
    for (base, part), parts in sorted(groups.items()):
        left, right = band_edges(base, part)

        def new_band(common, totals):
            mass, diagonal, spacing, weight = totals
            return LargeSieveBand(ConductorBand(left, right, Interval(0, mass), Interval(0, diagonal),
                                                 Interval(0, spacing)), common, Interval(0, weight))

        boxes = tuple(new_band(common, totals) for common, totals in sorted(parts.items()))
        if len(boxes) == 1:
            result.append(boxes)
        else:
            merged = tuple(sum(part[i] for part in parts.values()) for i in range(3))
            pooled = new_band(1, (*merged, max(part[3] for part in parts.values())))
            result.append((pooled, *boxes))
    return tuple(result)


@lru_cache(maxsize=2)
def full_conductor_support(step, capacity, cutoff, average=False):
    """Bound the all-prime conductor mass after exact signed regrouping."""
    edges = [floor_exp(i * step) for i in range(cutoff + 1)]
    primes = tuple(odd_primes(edges[-1]))
    costs = tuple(bisect_left(edges, p) for p in primes)
    signed = {}
    factors = {}
    supports = 0

    def visit(last=len(primes), left=capacity, even=True, divisors=((1, 1, 1, 1),)):
        yield even, divisors
        ceiling = (left - 1) // 3 if even else left
        for i in range(bisect_right(costs, ceiling, hi=last)):
            p = primes[i]
            extended = divisors + tuple((f * p, g * (p - 1), count * (p - 2), spacing * (2 * p - 3))
                                        for f, g, count, spacing in divisors)
            yield from visit(i, left - costs[i], not even, extended)

    for even, divisors in visit():
        supports += 1
        numerator = SCALE if even else -SCALE
        value = numerator // divisors[-1][1]
        for f, phi_f, primitive_count, spacing in divisors:
            previous = signed.get(f)
            if previous is None:
                signed[f] = value
                factors[f] = phi_f, primitive_count, spacing
            else:
                signed[f] = previous + value
    masses = {}
    for f, value in signed.items():
        if f == 1:
            continue
        phi, primitive_count, spacing = factors[f]
        lower = max(0, value, -value - supports)
        upper = max(-value, value + supports)
        key = conductor_bin(f)
        totals = masses.setdefault(key, [0] * 6)
        totals[0] += lower * phi
        totals[1] += upper * phi
        totals[2] += lower * primitive_count
        totals[3] += upper * primitive_count
        totals[4] += lower * spacing // f
        totals[5] += ceil_div(upper * spacing, f)
    bands = tuple(ConductorBand(*band_edges(base, part),
                               Interval(lo, hi), Interval(dl, dh), Interval(sl, sh))
                  for (base, part), (lo, hi, dl, dh, sl, sh) in sorted(masses.items()))
    averages = transferred_conductor_bands(primes, supports, signed, factors, visit) if average else ()
    return ConductorSupport(primes, bands, supports, averages)


@lru_cache(maxsize=32)
def relevant_sieve_primes(primes, left, right):
    """Include every prime in the short variable that can divide a modulus."""
    begin = bisect_left(primes, floor_exp(left))
    end = bisect_right(primes, floor_exp(right))
    return primes[begin:end]


def deletion_moments(primes, limit):
    """Upper bounds for the two positive sums over prime factors in this window."""
    product = 1
    raised, harmonic = 0, 0
    for p in primes:
        if product * p > limit:
            break
        product *= p
        root = isqrt(p * SCALE**2)
        raised += ceil_div(SCALE**2, root * (p - 1))
        harmonic += ceil_div(SCALE, p - 1)
    return Interval(raised, raised), Interval(harmonic, harmonic)


@lru_cache(maxsize=512)
def totient_ratio(primes, limit):
    """Bound f/phi(f) for squarefree f in the band using the smallest factors."""
    product = 1
    result = Q(1)
    for p in primes:
        if product * p > limit:
            break
        product *= p
        result *= Q(p, p - 1)
    return result


def prime_spacing_with_bruntitchmarsh(diagonal, spacing, hi, ratio):
    """Combine odd-integer spacing with the interval Brun–Titchmarsh estimate."""
    bound = spacing.hi
    for log_gap in (6, 8, 10, 12, 14, 16):
        proportion = 4 * ratio / log_gap
        if proportion >= 1:
            continue
        short_gap = (I(2 * hi) * exp(log_gap) * diagonal).hi
        if short_gap < spacing.hi:
            candidate = proportion * spacing.hi + (1 - proportion) * short_gap
            bound = min(bound, ceil_div(candidate.numerator, candidate.denominator))
    return Interval(bound, bound)
