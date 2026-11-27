"""Numerical bounds for the quadratic weight x(1-x) on [0,1]."""

from fractions import Fraction as Q
from functools import cache
from math import isqrt

from bounds import I, SCALE, Interval, exp, log
from finite import odd_primes


@cache
def harmonic_number(count):
    return sum((Q(1, j) for j in range(1, count + 1)), Q(0))


@cache
def beta_log_mellin_bound(log_ceiling, terms):
    """Relative bound for the Mellin transform with the logarithm truncation."""
    total = harmonic_number(terms) / log_ceiling
    assert 0 <= total < 1
    if terms > 4:
        return 1 + total
    discount = sum((Q(15, (2 * j + 3) * (2 * j + 5) * j) for j in range(1, terms + 1)), Q(0))
    return 1 - (1 - total / 2) * discount / log_ceiling


@cache
def beta_zero_bound(log_modulus, minimum_log=None):
    """Bound the zero sum at a log modulus or the base part of a factored modulus."""
    archimedean = I(Q(115, 386))
    conductor = I(Q(50, 193) * log_modulus)
    pole_log = log_modulus if minimum_log is None else minimum_log
    pole = Q(3, 5) * exp(-pole_log / 2)
    return max(I(Q(3, 5)).hi, (conductor - archimedean + pole).hi)


@cache
def primitive_beta_offset():
    """An upper constant for the zero sum of an individual primitive character."""
    alpha, sigma, limit = Q("1.93"), Q("2.43"), 128
    derivative = I(0)
    for p in (2, *odd_primes(limit)):
        lp = log(p)
        derivative += lp / (exp(sigma * Q(lp.lo, SCALE)) - 1)
    lp = log(limit)
    delta = sigma - 1
    derivative += (exp(-delta * Q(lp.lo, SCALE)) * (lp / delta + 1 / delta**2)
                   / (1 - exp(-sigma * Q(lp.lo, SCALE))))
    archimedean = log((sigma + 1) / Q("6.28")) / 2 - 1 / (2 * (sigma + 1))
    assert ((derivative + archimedean) / alpha).hi < I(Q(-1, 16)).lo
    return Q(-1, 16)


@cache
def normalized_prime_power(t, power):
    """Enclose e^(-(power+1)t) sum_{p <= exp(t)} p**power for t >= 8."""
    assert t >= 8 and power >= 1
    t = Q(t)
    d = (power + 1) * t
    common = (1 + 1 / d + 2 / d**2) / d
    error = I((1 + Q(2 * power, 2 * power + 1)) * t / 25) * exp(-t / 2)
    error += 2 * exp(-(power + 1) * (t - 8))
    lower = (I(common + 6 / d**4) - error).lo
    upper = (I(common + 8 / d**4) + error).hi
    return Interval(lower, upper)


@cache
def beta_moment_upper(t, log_ceiling, terms=0):
    """A decreasing analytic upper bound for the full quadratic prime moment."""
    first = normalized_prime_power(t, 1)
    second = normalized_prime_power(t, 2)
    bound = first.upper() - second.lower()
    for j in range(1, terms + 1):
        left = normalized_prime_power(t, j + 1).lower()
        right = normalized_prime_power(t, j + 2).upper()
        bound += (right - left) / (j * log_ceiling)
    return bound.upper()


def beta_prefix_lower(r, u_low, u_high, log_ceiling, terms):
    """Lower the normalized contribution of p <= exp(r) for all log U in the bin."""
    assert r <= u_low <= u_high
    p1 = normalized_prime_power(r, 1).lower()
    p2 = normalized_prime_power(r, 2).upper()

    def endpoint(u):
        x = exp(r - u)
        return (x * x * (p1 - x * p2)).lo

    lower = max(0, min(endpoint(u_low), endpoint(u_high)))
    return (Interval(lower, lower) * (1 - harmonic_number(terms) / log_ceiling)).lo


@cache
def beta_kernel_moments():
    """Enclose the three positive-half-line log moments of the Mellin kernel."""
    end = Q(32)
    step = Q(1, 64)
    m0 = m1 = m2 = I(0)
    for j in range(int(end / step)):
        t = j * step
        product = (t**2 + Q(9, 4)) * (t**2 + Q(25, 4))
        root_lower = isqrt(I(product).lo * SCALE)
        mass = (I(step) / Interval(root_lower, root_lower)).upper()
        frequency = log(4 + t + step).upper()
        m0 += mass
        m1 += mass * frequency
        m2 += mass * frequency * frequency
    ell = log(end)
    m0 += 1 / end
    m1 += (ell + 1) / end + 2 / end**2
    m2 += (ell * ell + 2 * ell + 2) / end
    m2 += (4 * ell + 2) / end**2 + Q(16, 3) / end**3
    return m0.upper(), m1.upper(), m2.upper()
