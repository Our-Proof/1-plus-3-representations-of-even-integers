"""Selberg square bounds with a fixed all-prime weight."""

from array import array
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache, lru_cache
from math import gcd, isqrt, prod

from bounds import I, SCALE, Interval, ceil_div, log
from conductor import band_edges, conductor_bin
from finite import floor_exp, odd_primes


def squarefree_moments(radii):
    """Enclose the first three sums of n^j h(n), h(p)=1/(p-2)."""
    radii = sorted(set(radii))
    limit = radii[-1]
    smallest = array("I", range(limit + 1))
    for p in odd_primes(isqrt(limit)):
        for n in range(p * p, limit + 1, 2 * p):
            if smallest[n] == n:
                smallest[n] = p

    lo = [0] * (limit // 2 + 1)
    hi = lo[:]
    lo[0] = hi[0] = SCALE
    lower = [0, 0, 0]
    upper = [0, 0, 0]
    answer = {}
    n = 1
    for radius in radii:
        while n <= radius:
            idx = n // 2
            if n > 1:
                p = smallest[n]
                m = n // p
                if m % p:
                    lo[idx] = lo[m // 2] // (p - 2)
                    hi[idx] = ceil_div(hi[m // 2], p - 2)
            weight = 1
            for j in range(3):
                lower[j] += lo[idx] * weight
                upper[j] += hi[idx] * weight
                weight *= n
            n += 2
        answer[radius] = tuple(Interval(a, b) for a, b in zip(lower, upper))
    return answer


def selberg_terms(radius, moments, taper):
    """Main expectation and squared coefficient mass for one Selberg square."""
    g0, g1, g2 = moments
    slope = taper / radius
    norm = g0 - slope * g1
    principal = (g0 - 2 * slope * g1 + slope * slope * g2) / (norm * norm)
    absolute = (g1 - slope * g2).positive() / norm
    return principal.upper(), (absolute * absolute).upper()


@cache
def all_prime_squares(step, last):
    radii = [floor_exp(k * step) for k in range(last + 1)]
    moments = squarefree_moments(radii)
    tapers = (Q(0), Q(1, 2), Q(1))
    return tuple(tuple(selberg_terms(r, moments[r], t)
                       for t in tapers if t < 1 or r > 1)
                 for r in radii)


def squarefree_factors(radius, cutoff):
    """Factor the odd squarefree integers on the permitted prime set."""
    least = array("I", range(radius + 1))
    for p in odd_primes(isqrt(radius)):
        for n in range(p * p, radius + 1, 2 * p):
            if least[n] == n:
                least[n] = p
    factors = {1: ()}
    for d in range(3, radius + 1, 2):
        p = least[d]
        tail = d // p
        if p <= cutoff and tail % p and tail in factors:
            factors[d] = (p,) + factors[tail]
    return factors


def selberg_dual(factors, radius, taper):
    raw = {d: I((1 - taper * Q(d, radius)) / prod(p - 2 for p in primes))
           for d, primes in factors.items()}
    norm = sum(raw.values(), I(0))
    return {d: weight / norm for d, weight in raw.items() if weight.hi}


def square_conductors(factors, dual):
    """Enclose phi(f) times the signed square coefficient at each conductor."""
    common = {}
    phi = {}
    for d, primes in factors.items():
        phi[d] = prod(p - 1 for p in primes)
        divisions = [(1, 1, 1)]
        for p in primes:
            outside = [(u, ph, c * (p - 2)) for u, ph, c in divisions]
            inside = [(u * p, ph * (p - 1), c * (p - 3)) for u, ph, c in divisions if p > 3]
            divisions = outside + inside
        common[d] = divisions

    entries = [(d, weight, len(factors[d]) % 2) for d, weight in dual.items()]
    totals = {}
    for i, (d, ad, sign_d) in enumerate(entries):
        for j in range(i + 1):
            e, ae, sign_e = entries[j]
            shared = gcd(d, e)
            difference = (d // shared) * (e // shared)
            factor = phi[d] * phi[e] // phi[shared]**2
            if i != j:
                factor *= 2
            lo, hi = ad.lo * ae.lo * factor, ad.hi * ae.hi * factor
            if sign_d != sign_e:
                lo, hi = -hi, -lo
            for u, phi_u, multiplier in common[shared]:
                conductor = difference * u
                c = phi_u * multiplier
                ends = totals.setdefault(conductor, [0, 0])
                ends[0] += lo * c
                ends[1] += hi * c
    return {f: Interval(lo // SCALE, ceil_div(hi, SCALE)) for f, (lo, hi) in totals.items()}


@dataclass(frozen=True)
class SignedSquare:
    log_level: Q
    primes: int
    principal: int
    mass: int
    log_mass: int


@lru_cache(maxsize=144)
def signed_square(radius, cutoff, taper):
    factors = squarefree_factors(radius, cutoff)
    dual = selberg_dual(factors, radius, taper)
    coefficients = square_conductors(factors, dual)
    bands = {}
    for f, value in coefficients.items():
        if f > 1:
            key = conductor_bin(f)
            bands[key] = bands.get(key, 0) + max(-value.lo, value.hi)
    principal = coefficients[1].hi
    mass = principal + sum(bands.values())
    degree = sum(ceil_div(log(band_edges(*key)[1]).hi * weight, SCALE) for key, weight in bands.items())
    return SignedSquare(Q(2 * log(radius).hi, SCALE), sum(d > 1 and len(primes) == 1 for d, primes in factors.items()),
                        principal, mass, degree)
