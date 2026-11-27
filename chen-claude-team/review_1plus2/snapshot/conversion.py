"""Directed upper bounds for the Chen conversion main term and its fee budget."""

from argparse import ArgumentParser
from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from time import perf_counter

from bounds import I, SCALE, as_text, ceil_div, exp, exp_times, log
from finite import EXACT_LOG, floor_exp, odd_primes
from ordinary import PrimeGrid, Sieve, Y_RATES, Z_RATES, budgets, fixed
from smoothing import beta_moment_upper, beta_prefix_lower, harmonic_number


@cache
def prime_moment_floor(t):
    """Lowers e^(-2t) times sum_{p <= exp(t)} p for t >= 8."""
    assert t >= 8
    return max(0, (I((1 + Q(1, 2) / t + Q(1, 2) / t**2) / (2 * t)) - I(t / 15) * exp(-t / 2)
                   - 8_000_000 * exp(-2 * t)).lo)


@cache
def prime_moment_ceiling(t):
    """Upper bounds the same moment ratio for t >= 8."""
    assert t >= 8
    return (I((1 + Q(1, 2) / t + Q(13, 20) / t**2) / (2 * t)) + I(t / 15) * exp(-t / 2)
            + 8_000_000 * exp(-2 * t)).hi


@dataclass(frozen=True)
class TripleMass:
    """Upper bounds in units X/L, grouped by the cost of the least prime."""

    zero_medium: int
    one_medium: tuple[int, ...]


def triple_mass(primes, cell, grid=None, beta_log_terms=None):
    a, b, h, z, y = cell.a, cell.b, cell.h, cell.z, cell.y
    assert y * h >= 8
    if beta_log_terms is not None:
        assert 0 <= beta_log_terms and harmonic_number(beta_log_terms) < b
    last_q = int(b / (3 * h)) + 1
    last_r = int((b / h - z) / 2) + 1
    grid = PrimeGrid(primes, h) if grid is None else grid
    assert grid.h == h and grid.primes is primes
    grid.through(max(last_q, last_r, y))
    masses = {j: grid.inverse_mass(j) for j in range(z + 1, max(last_q, last_r, y) + 1)}

    excess = 0
    partial = [0] * (y + 1)
    for j in range(z + 1, max(last_q, y) + 1):
        if masses[j] == 0:
            continue
        q_low = (j - 1) * h
        for k in range(max(y + 1, j), last_r + 1):
            r_low = (k - 1) * h
            if q_low + 2 * r_low >= b:
                break
            if masses[k] == 0:
                continue
            u_low = max(r_low, a - (j + k) * h)
            u_high = b - q_low - r_low
            if beta_log_terms is None:
                kept = prime_moment_ceiling(u_low)
                removed = prime_moment_floor(r_low) * exp(2 * (r_low - u_high)).lo // SCALE
            else:
                kept = beta_moment_upper(u_low, b, beta_log_terms).hi
                removed = beta_prefix_lower(r_low, u_low, u_high, b, beta_log_terms)
            if j == k:
                den = 2 * SCALE**2
            else:
                den = SCALE**2
            amount = ceil_div(masses[j] * masses[k] * max(0, kept - removed), den)
            if j <= y:
                partial[j] += amount
            else:
                excess += amount
    normalization = I((2 if beta_log_terms is None else 6) * b)
    one_medium = tuple((normalization * fixed(x)).hi for x in partial)
    return TripleMass((normalization * fixed(excess)).hi, one_medium)


def survival_upper(box):
    result = I(1)
    for p in box.small:
        result *= I(Q(p - 2, p - 1))
    return (result * exp(-Q(box.rest_mass.lo, SCALE))).upper()


def missing_factor(primes, cell, cut):
    """Bound the correction from primes dividing N between z and the cutoff."""
    zlog, slog = cell.z * cell.h, cut * cell.h
    if cut == cell.z:
        return I(1)
    if slog <= EXACT_LOG:
        lo = bisect_right(primes, floor_exp(zlog))
        hi = bisect_right(primes, floor_exp(slog))
        stop = exp(cell.b).hi
        mass = I(1)
        product = 1
        for p in primes[lo:hi]:
            if product * p * SCALE > stop:
                break
            product *= p
            mass *= I(Q(p - 1, p - 2))
        return mass.upper()
    sz = exp(-zlog)
    bound = (I(cell.b / zlog) * sz / (1 - 2 * sz)).upper()
    return exp(Q(bound.hi, SCALE)).upper()


@dataclass(frozen=True)
class Conversion:
    cutoff: int
    capacity: int
    theta: Q
    support: int
    main: int
    endpoint: int
    allowance: int
    uniform_coefficient: int


THETAS = tuple(map(Q, (".36", ".385", ".41", ".428", ".445", ".46", ".475", ".49", ".5")))


def switch_options(primes, ordinary, theta_values, grid=None):
    cell = ordinary.cell
    h, a, b, z, y = cell.h, cell.a, cell.b, cell.z, cell.y
    mass = triple_mass(primes, cell, grid)
    cap = int(max(theta_values) * a / h)
    sieve = Sieve(primes, h, cap, y, grid)
    sieve.advance(z)
    v = Q(ordinary.volume_lower.lo, SCALE)
    upper_ratio = I(1)
    correction = 0
    base = 2 * mass.zero_medium + sum(mass.one_medium)
    best_main = {}
    for j in range(z, min(y, cap) + 1):
        if j > z:
            upper_ratio = (upper_ratio * survival_upper(sieve.bins[j])).upper()
            s = exp(-(j - 1) * h)
            correction += (fixed(mass.one_medium[j]) * s / (1 - 2 * s)).hi
        sieve.advance(j)
        ratio = (upper_ratio * missing_factor(primes, cell, j)).upper()
        endpoint = exp_times(2 * b / v, j * h - a).hi
        for theta in theta_values:
            k = int(theta * a / h)
            if k < j:
                continue
            gap = sieve.gaps[0][k]
            support = sieve.counts[0][k]
            main = (fixed(ceil_div(base + correction, 2)) * ratio * fixed(SCALE + gap)).hi
            remaining = ordinary.clearance.lo - main - endpoint
            if remaining > 0:
                # r_mix(d) <= K sqrt(N)/log N is sufficient for this K.
                coefficient = exp_times(Q(remaining, SCALE) * v / (2 * support), a / 2).lo
            else:
                coefficient = 0
            option = Conversion(j, k, theta, support, main, endpoint, remaining, coefficient)
            if theta not in best_main or remaining > best_main[theta].allowance:
                best_main[theta] = option
    return mass, list(best_main.values())


def report(ordinary, mass, options):
    from ordinary import format_row

    print(format_row(ordinary), flush=True)
    print(f"  triple masses upper (zero,one) = {as_text(fixed(mass.zero_medium),True)}, "
          f"{as_text(fixed(sum(mass.one_medium)),True)}", flush=True)
    for o in options:
        print(f"  theta={float(o.theta):.3f} log z_s={float(o.cutoff*ordinary.cell.h):.4f} "
              f"support<={o.support} main<={as_text(fixed(o.main), True)} "
              f"end<={as_text(fixed(o.endpoint), True)} "
              f"allowance>={as_text(fixed(o.allowance))} "
              f"sufficient K={as_text(fixed(o.uniform_coefficient))}", flush=True)


def main():
    if not __debug__:
        raise SystemExit("Keep Python assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--starts", nargs="+", default=("42.83", "150", "221.83", "222"))
    parser.add_argument("--width", default=".17")
    parser.add_argument("--choose", choices=("ordinary", "chen"), default="ordinary")
    args = parser.parse_args()
    started = perf_counter()
    primes = odd_primes(floor_exp(Q(EXACT_LOG)))
    grids = {}
    for left in args.starts:
        a = Q(left)
        h = Q(1, 16) if a < 60 else Q(1, 8)
        grid = grids.setdefault(h, PrimeGrid(primes, h))
        if args.choose == "chen":
            rs = budgets(primes, a, a + Q(args.width), h, (Q(".093"),), (Q(".3332"),), grid=grid)
        else:
            rs = budgets(primes, a, a + Q(args.width), h, Z_RATES, Y_RATES, grid=grid)
        ordinary = max(rs, key=lambda v: v.clearance.lo)
        mass, options = switch_options(primes, ordinary, THETAS, grid)
        report(ordinary, mass, options)
    print(f"elapsed {perf_counter() - started:.2f}s")


if __name__ == "__main__":
    main()
