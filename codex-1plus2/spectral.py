"""Chen conversion with one Mellin variable and two short character moments."""

from argparse import ArgumentParser
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from functools import cache
from math import isqrt
from time import perf_counter

from bounds import I, SCALE, as_text, ceil_div, exp, exp_times, log
from conversion import (missing_factor, prime_moment_ceiling, survival_upper,
                        switch_options, triple_mass)
from finite import EXACT_LOG, floor_exp, log_pnt_error, min_capacity, odd_primes
from ordinary import Sieve, budgets, fixed, format_row

DELTA = Q(1, 1000)   # Length of the log-average at the product boundary.
RAMP = Q(1, 100)     # Length of each log-ramp in the long prime window.


@cache
def harmonics(a, b):
    """Upper bound for sum 1/p in a closed logarithmic interval."""
    assert Q("3.2") <= a <= b
    return (log(b / a) + log_pnt_error(a) + log_pnt_error(b)).upper()


@dataclass(frozen=True)
class Family:
    factor: Q
    q_lo: Q
    q_hi: Q
    r_lo: Q
    r_hi: Q
    s_lo: Q
    s_hi: Q


def families(cell):
    z, y = cell.z * cell.h, cell.y * cell.h
    b = cell.b + DELTA
    assert b > z + 2 * y
    small = (b - z) / 2
    large = b - z - y
    out = [Family(Q(1, 4), z, y, y, small, y, small),
           Family(Q(1, 2), z, y, y, small, small, large)]
    if b > 3 * y:
        short0 = (b - y) / 2
        long0 = b - 2 * y
        out.extend((Family(Q(1, 6), y, short0, y, short0, y, short0),
                    Family(Q(1, 2), y, short0, y, short0, short0, long0)))
    return out


def smoothed_mass(primes, cell, expanded, cutoff):
    """Majorize the local main term, in units X/L, before sifting factors."""
    b, h = cell.b, cell.h
    zl, yl = cell.z * h, cell.y * h
    raw = triple_mass(primes, replace(cell, a=cell.a + DELTA, b=b + DELTA))

    # For true one-medium triples only the first factor can be below z_s.
    small_prime_cost = 0
    for j in range(cell.z + 1, cutoff + 1):
        x = exp(-(j - 1) * h)
        small_prime_cost += (fixed(raw.one_medium[j]) * x / (1 - 2 * x)).hi
    centre = fixed(raw.zero_medium + ceil_div(sum(raw.one_medium) + small_prime_cost, 2))

    # The extras from ramps are contained in strips around y or the short cap.
    # The r-sum in each is bounded by the prime first moment at its least log.
    strips = I(0)
    top = cell.b + DELTA
    for f in expanded:
        strip = harmonics(f.s_lo - RAMP, f.s_lo + RAMP)
        if f.s_hi < top - f.q_lo - f.r_lo:
            strip += harmonics(f.s_hi - RAMP, f.s_hi + RAMP)
        strips += I(f.factor) * harmonics(f.q_lo, f.q_hi) * strip
    strips *= I(2 * b) * fixed(prime_moment_ceiling(yl))
    yrec = exp(-yl)
    repeats = I(6 * b) * yrec / (1 - yrec)
    zrec = exp(-zl)
    removal = 1 + zrec / (1 - 2 * zrec)
    return ((centre + (strips + repeats) * removal) * exp(2 * DELTA)).upper()


def positive_bin(base, j, coefficients):
    """Accumulate weighted Rosser supports. Coefficients are nonnegative."""
    n = len(base[0])
    result = [row[:] for row in base]
    for r, value in enumerate(coefficients, 1):
        offset = r * j
        for side in (0, 1):
            row = result[side]
            old = base[side ^ (r % 2)]
            for k in range(min_capacity(side, r, j), n):
                row[k] += ceil_div(value * old[k - offset], SCALE)
    return result


def weighted_support(sieve, cap, cutoff, sigma):
    base = [[SCALE] * (cap + 1) for _ in range(2)]
    for j in range(1, cutoff + 1):
        box = sieve.bins[j]
        if box.mass.hi == 0:
            continue
        power = exp((1 - sigma) * box.b)
        mass = (box.mass * power).upper()
        stop = cap // j
        if box.b <= EXACT_LOG:
            stop = min(stop, box.known_count)
        coefficients = []
        er = I(1)
        for r in range(1, stop + 1):
            er = (er * mass / r).upper()
            coefficients.append(er.hi)
        base = positive_bin(base, j, coefficients)
    return fixed(base[0][cap])


@cache
def zerokernel(a, b):
    """A and B in the sums of Fourier envelopes for unit zero intervals."""
    a, b = a - RAMP, b + RAMP
    zero = log(b / a).upper()
    first = I(3 / a).upper()
    second = I(4 / (RAMP * a) + 5 / a**2).upper()
    short = zero
    long = I(0)
    J = 512
    for n in range(1, J + 1):
        t = n - Q(1, 2)
        envelope = fixed(min(zero.hi, (first / t).hi, (second / (t * t)).hi))
        short += 2 * envelope
        long += 2 * envelope * log(n + 1)
    end = J - Q(1, 2)
    short += 2 * second / end
    long += 2 * second * ((log(end) + 1) / end + I(1 / end**2))
    return short.upper(), long.upper()


def spectral_integral(b, logd, first, last):
    """Bound the integral of the absolute Mellin kernel times one prime sum."""
    A, B = zerokernel(first, last)
    t = first - RAMP
    assert t >= 8
    logarithm = I(Q(5, 8)) * A
    # Trivial zeros (<1), prime powers (<=4+window/4), omitted primes.
    omitted = I((b + logd) / t) * exp(-t / 2)
    constant = logarithm * (logd + 12) + I(Q(5, 8)) * B + 5
    constant += I((last - first + 2 * RAMP) / 4) + omitted
    far = 2 / DELTA
    low_integral = I(Q(2, 3)) * (constant + logarithm * log(5))
    far_value = constant + logarithm * log(far + 4)
    high_integral = far_value + logarithm
    middle = log(far) * far_value
    return ((low_integral + middle + high_integral) * exp(3 * DELTA / 2) / Q("3.14")).upper()


def root_scaled(n):
    x = isqrt(n)
    return fixed(x + int(x * x < n))


@dataclass(frozen=True)
class Certificate:
    main: int
    endpoint: int
    remainder: int
    net: int
    counts: tuple


def certificate(primes, ordinary, o):
    cell = ordinary.cell
    a, b, h = cell.a, cell.b, cell.h
    cutoff, cap = o.cutoff, o.capacity
    assert cutoff * h < cell.y * h - RAMP
    expanded = families(cell)
    sieve = Sieve(primes, h, cap, cutoff)
    sieve.advance(cutoff)
    ratio = I(1)
    for j in range(cell.z + 1, cutoff + 1):
        ratio = (ratio * survival_upper(sieve.bins[j])).upper()
    ratio = (ratio * missing_factor(primes, cell, cutoff)).upper()
    mass = smoothed_mass(primes, cell, expanded, cutoff)
    main = (mass * ratio * fixed(SCALE + sieve.gaps[0][cap])).hi

    count0 = I(sieve.counts[0][cap])
    count_half = weighted_support(sieve, cap, cutoff, Q(1, 2))
    count1 = weighted_support(sieve, cap, cutoff, Q(1))
    combined = I(0)
    for f in expanded:
        qmass = harmonics(f.q_lo, f.q_hi)
        rmass = harmonics(f.r_lo, f.r_hi)
        l2_mass = root_scaled(qmass.hi * rmass.hi)
        count = count0 + (exp(f.q_hi / 2) + exp(f.r_hi / 2)) * count_half
        count += exp((f.q_hi + f.r_hi) / 2) * count1
        integral = spectral_integral(b, cap * h, f.s_lo, f.s_hi)
        combined += I(f.factor) * count * l2_mass * integral

    v = Q(ordinary.volume_lower.lo, SCALE)
    remainder = exp_times(Q(combined.hi, SCALE) * (2 * a / v), -a / 2).hi
    net = ordinary.clearance.lo - main - o.endpoint - remainder
    return Certificate(main, o.endpoint, remainder, net, (count0, count_half, count1))


def main():
    if not __debug__:
        raise SystemExit("Keep Python assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--starts", nargs="+", default=("221.83",))
    parser.add_argument("--width", default=".17")
    parser.add_argument("--z", default=".093")
    parser.add_argument("--y", default=".313")
    parser.add_argument("--theta", nargs="+", default=(".421", ".425", ".428", ".432", ".44"))
    args = parser.parse_args()
    started = perf_counter()
    primes = odd_primes(floor_exp(Q(EXACT_LOG)))
    for left in args.starts:
        a = Q(left)
        h = Q(1, 16) if a < 60 else Q(1, 8)
        ordinary = next(budgets(primes, a, a + Q(args.width), h, (Q(args.z),), (Q(args.y),)))
        _, options = switch_options(primes, ordinary, tuple(map(Q, args.theta)))
        print(format_row(ordinary), flush=True)
        for o in options:
            result = certificate(primes, ordinary, o)
            print(f"  theta={float(o.theta):.4f} cutoff={float(o.cutoff*h):.4f} "
                  f"main<={as_text(fixed(result.main), True)} "
                  f"remainder<={as_text(fixed(result.remainder), True)} "
                  f"endpoint<={as_text(fixed(result.endpoint), True)} "
                  f"net>={as_text(fixed(result.net))}", flush=True)
    print(f"elapsed {perf_counter() - started:.2f}s")


if __name__ == "__main__":
    main()
