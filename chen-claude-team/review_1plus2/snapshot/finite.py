"""Rigorous closed-cell verification using finite Rosser weights."""

from argparse import ArgumentParser
from array import array
from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import compress
from functools import cache
from math import comb, isqrt, prod
from time import perf_counter

from bounds import I, SCALE, Interval, as_text, ceil_div, exp, exp_times, log


EXACT_LOG = 18


def floor_exp(x):
    if x == 0:
        return 1
    value = exp(x)
    a, b = value.lo // SCALE, value.hi // SCALE
    assert a == b, (x, a, b)
    return a


def odd_primes(limit):
    length = (limit + 1) // 2
    sieve = bytearray(b"\1") * length
    sieve[0] = 0
    for n in range(3, isqrt(limit) + 1, 2):
        if sieve[n // 2]:
            first = n * n // 2
            sieve[first::n] = bytes((length - 1 - first) // n + 1)
    return array("I", compress(range(1, limit + 1, 2), sieve))


def log_pnt_error(t):
    return I(Q(3, 25) * t) * exp(-t / 2)


def theta_error(t):
    return I(t * t / 25) * exp(t / 2)


@cache
def harmonic_bin_error(a, b):
    """Error in the reciprocal prime mass on a log interval [a,b]."""
    endpoint_bound = (log_pnt_error(a) + log_pnt_error(b)).hi
    if a >= 8:
        e = exp(-a / 2)
        integrated = I((b - a) * (a + 1)) * e
        theta_bound = ((I(a) * e + I(b) * exp(-b / 2) + integrated) / 25).hi
        endpoint_bound = min(endpoint_bound, theta_bound)
    return Interval(endpoint_bound, endpoint_bound)


def exact_elementary(primes, limit):
    coeffs = [I(1)] + [I(0)] * min(len(primes), limit)
    for i, p in enumerate(primes, 1):
        for r in range(min(i, len(coeffs) - 1), 0, -1):
            prev = coeffs[r - 1]
            coeffs[r] += Interval(prev.lo // (p - 1), ceil_div(prev.hi, p - 1))
    return coeffs


def from_moments(mass, max_weight, limit):
    """Bound e_r using the first moment and sum(g^2) <= max(g) sum(g)."""
    coeffs = [I(1)]
    if limit == 0:
        return coeffs
    coeffs.append(mass)
    top = [I(1), mass]
    for r in range(2, limit + 1):
        top.append(top[-1] * mass / r)
        repeats = top[r - 2] * mass * max_weight / 2
        coeffs.append(Interval(max(0, top[r].lo - repeats.hi), top[r].hi))
    return coeffs


class PrimeBin:
    def __init__(self, primes, a, b, exact_log=EXACT_LOG):
        self.a, self.b = a, b
        self.exact_log = exact_log
        self.small = ()
        self.known_count = 0
        self.rest_mass = I(0)
        self.max_weight = I(0)

        if a < exact_log:
            left = bisect_right(primes, floor_exp(a))
            right = bisect_right(primes, floor_exp(min(b, exact_log)))
            self.known_count = right - left
            if right > left:
                # Small primes have significant repeated-index corrections.
                split = min(right, bisect_right(primes, max(8192, floor_exp(a))))
                self.small = primes[left:split]
                if right > split:
                    total = sum(SCALE // (p - 1) for p in primes[split:right])
                    self.rest_mass += Interval(total, total + right - split)
                    self.max_weight = I(Q(1, primes[split] - 1)).upper()

        if b > exact_log:
            start = max(a, exact_log)
            center = log(b / start)
            radius = harmonic_bin_error(start, b).hi
            e = exp(-start)
            correction = (e / (1 - e)).hi  # sum 1/(p(p-1)) <= 1/floor(e^start)
            self.rest_mass += Interval(max(0, center.lo - radius), center.hi + radius + correction)
            self.max_weight = Interval(0, max(self.max_weight.hi, correction))

        mass = sum(SCALE // (p - 1) for p in self.small)
        self.mass = self.rest_mass + Interval(mass, mass + len(self.small))

    def count_upper(self):
        if self.b <= self.exact_log:
            return self.known_count
        start = max(self.a, self.exact_log)
        numerator = exp(self.b) - exp(start) + theta_error(self.b) + theta_error(start)
        return self.known_count + (numerator / start).hi // SCALE

    def elementary(self, limit):
        if self.b <= self.exact_log:
            limit = min(limit, self.known_count)
        small = exact_elementary(self.small, limit)
        if self.rest_mass.hi == 0:
            return small
        rest = from_moments(self.rest_mass, self.max_weight, limit)
        if len(small) == 1:
            return rest
        return [sum(small[k] * rest[r - k] for k in range(min(r, len(small) - 1) + 1))
                for r in range(limit + 1)]

    def survival_lower(self):
        survival = I(1)
        for p in self.small:
            survival = survival * I(Q(p - 2, p - 1))
        exponent = -Q(self.rest_mass.hi, SCALE - self.max_weight.hi)
        return (survival * exp(exponent)).lower()


def min_capacity(side, r, cost):
    """Integer threshold for r consecutive applications of the bin shift."""
    if side == 0:
        return (2 * ((r - 1) // 2) + 3) * cost + 1
    if r == 1:
        return cost
    return (2 * ((r - 2) // 2) + 4) * cost + 1


def add_count_bin(states, cost, count):
    size = len(states[0])
    result = [row[:] for row in states]
    for r in range(1, min((size - 1) // cost, count) + 1):
        choose = comb(count, r)
        shift = r * cost
        for side in (0, 1):
            row, old = result[side], states[side ^ (r % 2)]
            for k in range(min_capacity(side, r, cost), size):
                row[k] += choose * old[k - shift]
    return result


def add_weighted_count_bin(base, degrees, cost, coefficients):
    """Accumulate a positive support mass and its first rounded log-cost moment."""
    size = len(base[0])
    result = [row[:] for row in base]
    moment = [row[:] for row in degrees]
    for r, value in enumerate(coefficients, 1):
        offset = r * cost
        for side in (0, 1):
            row = result[side]
            opposite = side ^ (r % 2)
            old = base[opposite]
            previous_moment = degrees[opposite]
            new_moment = moment[side]
            for k in range(min_capacity(side, r, cost), size):
                mass = old[k - offset]
                row[k] += ceil_div(value * mass, SCALE)
                new_moment[k] += ceil_div(value * (previous_moment[k - offset] + offset * mass), SCALE)
    return result, moment


def add_gap_bin(states, cost, coeffs, survival):
    """Nonnegative upper bounds for the Rosser gaps divided by the sieve volume."""
    size = len(states[0])
    result = [row[:] for row in states]
    for r, coeff in enumerate(coeffs[1:], 1):
        if coeff.hi == 0:
            continue
        for side in (0, 1):
            row, old = result[side], states[side ^ (r % 2)]
            for k in range(min_capacity(side, r, cost), size):
                row[k] += ceil_div(coeff.hi * old[k - r * cost], SCALE)
            if side == (r - 1) % 2:
                first = 0 if r == 1 else min_capacity(side, r - 1, cost)
                end = min(size, (r + 2) * cost + 1)
                for k in range(first, end):
                    row[k] += coeff.hi
    return [[ceil_div(k * SCALE, survival.lo) for k in row] for row in result]


def check_recurrence():
    """Independently enumerate divisors, including ties and capacity equalities."""
    groups = ((1, (3, 5)), (2, (7,)), (3, (11, 13, 17)))
    cap = 25
    gaps = [[0] * (cap + 1) for _ in range(2)]
    counts = [[1] * (cap + 1) for _ in range(2)]
    for cost, primes in groups:
        survival = I(prod(Q(p - 2, p - 1) for p in primes)).lower()
        gaps = add_gap_bin(gaps, cost, exact_elementary(primes, len(primes)), survival)
        counts = add_count_bin(counts, cost, len(primes))

    active = [(cost, p) for cost, primes in groups for p in primes][::-1]
    size = len(active)
    volume = prod(Q(p - 2, p - 1) for _, p in active)
    for side in (0, 1):
        for k in range(3 if side else 0, cap + 1):
            support = {}
            for mask in range(1 << size):
                chosen = [pair for i, pair in enumerate(active) if mask & (1 << i)]
                spent = 0
                for i, (cost, _) in enumerate(chosen):
                    if spent + cost > k or (i % 2 == side and spent + 3 * cost >= k):
                        break
                    spent += cost
                else:
                    support[mask] = ((-1) ** len(chosen), prod(Q(1, p - 1) for _, p in chosen))
            assert len(support) == counts[side][k]
            mass = sum(sign * g for sign, g in support.values())
            gap = (mass / volume - 1) * (1 if side == 0 else -1)
            assert 0 <= gap * SCALE <= gaps[side][k]
            for available in range(1 << size):
                pointwise = sum(sign for d, (sign, _) in support.items() if d & available == d)
                assert (int(available == 0) - pointwise) * (1 if side else -1) >= 0


@dataclass(frozen=True)
class Cell:
    a: Q
    b: Q
    z: int
    y: int
    level: int


def square_mass(primes, z):
    if z >= 9:
        e = exp(-z)
        return e / (1 - e)
    first = bisect_right(primes, floor_exp(z))
    last = bisect_right(primes, 10000)
    upper = sum(ceil_div(SCALE, p * (p - 1)) for p in primes[first:last])
    upper += ceil_div(SCALE, 10000)
    return Interval(0, upper)


def square_and_endpoint_fee(L):
    # Normalize by N/2. For q <= N^(1/4) pay the pointwise error, and
    # over greater q (all integers suffice) use at most N/q^2 terms of weight L.
    e = exp(-L / 4)
    return I(Q(27, 50) * L) * e + I(2 * L) * e / (1 - e) + I(4 * L) * exp(-L / 2)


def check_a5_anchor():
    """Check the first 1+3 cell with A5's small blocks and multiplicity weight."""
    a, b = Q("42.83"), Q("42.883")
    h, z, y = Q(1, 16), 56, 243
    q_square, exact = 9041, 10**6
    presieve = (3, 5, 7, 11)
    middle = (13, 17, 19, 23, 29, 31)
    primes = odd_primes(floor_exp(Q(16)))
    assert y * h < 16 and floor_exp(Q(16)) >= exact
    assert tuple(primes[:bisect_right(primes, floor_exp(z * h))]) == presieve + middle
    assert (prod(presieve) * exp(y * h)).hi < exp(a).lo
    assert prod(presieve) * q_square**2 * SCALE < exp(a).lo

    lam = 4 - b / (y * h)
    assert lam > 1
    volume = I(prod(Q(p - 2, p - 1) for p in presieve))
    middle_mass = I(sum(Q(1, p - 1) for p in middle))
    first_power_count = Q(0)
    first_power_mass = I(0)
    for j in range(z + 1, y + 1):
        box = PrimeBin(primes, (j - 1) * h, j * h)
        weight = Q(y - j + 1, y)
        first_power_count += weight * box.known_count
        first_power_mass += I(weight) * box.mass
    start = bisect_right(primes, floor_exp(z * h))
    split = bisect_right(primes, q_square)
    end = bisect_right(primes, exact)
    small_squares = primes[start:bisect_right(primes, 10000)]
    higher_power_mass = sum(ceil_div(SCALE, (p - 1)**2) for p in small_squares)
    higher_power_mass += ceil_div(SCALE, 9999)
    main = volume * (1 - middle_mass - (first_power_mass + Interval(0, higher_power_mass)) / lam)

    count = 2**len(presieve) * (1 + len(middle) + (first_power_count + split - start) / lam)
    ap = exp_times(Q(11, 10) * a * count, -a / 2)
    square_tail = sum(ceil_div(SCALE, p**2) for p in primes[split:end]) + ceil_div(SCALE, exact)
    cube_tail = sum(ceil_div(SCALE, p**2 * (p - 1)) for p in primes[start:end])
    cube_tail += ceil_div(SCALE, exact**2)
    factor = prod(Q(p + 1, p) for p in presieve)
    trivial = I(2 * b * factor / lam) * Interval(0, square_tail + cube_tail)
    endpoint = I(4 * a) * exp(-a / 2)
    net = main - ap - trivial - endpoint
    assert net.lo > 0
    print(f"A5 anchor [42.83,42.883], main >= {as_text(main)}, AP <= {as_text(ap, True)}, "
          f"higher powers <= {as_text(trivial, True)}, endpoints <= {as_text(endpoint, True)}, "
          f"net >= {as_text(net)} (units N/2)")


def verify_cell(cell, h, bins, primes, counts, gaps, volume):
    a, b, z, y, k = cell.a, cell.b, cell.z, cell.y, cell.level
    assert 0 < z < y <= k and k * h <= a / 2 and a <= b
    lam = 4 - b / (h * y)
    assert lam > 1
    minus = I(1) - Interval(0, gaps[1][k])
    upper = I(0)
    weighted_counts = Q(0)
    for j in range(z + 1, y + 1):
        bin_data = bins[j]
        weight = Q(y - j + 1, y)
        value = I(1) + Interval(0, gaps[0][k - j])
        upper += I(weight) * bin_data.mass * value
        if counts is not None:
            weighted_counts += weight * bin_data.count_upper() * counts[0][k - j]

    square = square_mass(primes, h * z)
    endpoint = square_and_endpoint_fee(a)
    remainder = I(Q(27, 50) * a) * exp(k * h - a / 2)
    if counts is not None:
        cost = counts[1][k] + weighted_counts / lam
        bound = exp_times(Q(27, 50) * a * cost, -a / 2)
        remainder = Interval(0, min(remainder.hi, bound.hi))
    weighted_main = upper / lam
    bracket = minus - weighted_main
    assert bracket.lo > 0, (cell, "normalized main term nonpositive")
    net = bracket * volume - square - endpoint - remainder
    return net, minus, weighted_main, volume, square, endpoint, remainder


def band(cells, h, primes, use_counts):
    cap = max(c.level for c in cells)
    bins = [None] + [PrimeBin(primes, (j - 1) * h, j * h)
                     for j in range(1, max(c.y for c in cells) + 1)]
    gaps = [[0] * (cap + 1) for _ in range(2)]
    volume = I(1)
    counts = [[1] * (cap + 1) for _ in range(2)] if use_counts else None
    last = 0
    rows = []
    for c in sorted(cells, key=lambda c: c.z):
        for j in range(last + 1, c.z + 1):
            coeffs = bins[j].elementary(cap // j + 1)
            if len(coeffs) > 1:
                survival = bins[j].survival_lower()
                volume = (volume * survival).lower()
                gaps = add_gap_bin(gaps, j, coeffs, survival)
            if use_counts:
                counts = add_count_bin(counts, j, bins[j].count_upper())
        last = c.z
        rows.append((c, verify_cell(c, h, bins, primes, counts, gaps, volume)))
    return sorted(rows, key=lambda row: row[0].a)


def make_cells(start, end, steps, h, z_exponent, y_exponent, level):
    a = Q(start)
    while a < end:
        # A bounded decimal width keeps the certificates easy to inspect.
        b = min(end, Q(int(a * steps * 100), 100))
        assert a < b
        yield Cell(a, b, int(z_exponent * a / h), int(y_exponent * a / h), int(level * a / h))
        a = b


# All entries are exact rationals.
BANDS = (
    ("42.83", 60, "1.018", "0.0625", ".089", ".412", ".486", True),
    ("60", 130, "1.025", "0.125", ".092", ".408", ".477", True),
    ("130", 220, "1.027", "0.125", ".096", ".402", ".461", True),
    ("220", 440, "1.03", "0.25", ".105", ".388", ".440", False),
    ("440", 1000, "1.045", "0.5", ".105", ".388", ".440", False),
    ("1000", 2500, "1.05", "1", ".105", ".388", ".440", False),
    ("2500", 6000, "1.05", "2", ".105", ".388", ".440", False),
    ("6000", 12000, "1.05", "4", ".105", ".388", ".440", False),
)


def main():
    if not __debug__:
        raise SystemExit("The verifier requires Python assertions to be enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bands", nargs="+", type=int, choices=range(1, len(BANDS) + 1),
                        help="1-based band numbers")
    parser.add_argument("--detail", action="store_true", help="show every cell and fee")
    parser.add_argument("--a5-anchor", action="store_true", help="check the initial A5 cell")
    args = parser.parse_args()
    started = perf_counter()
    if args.a5_anchor:
        check_a5_anchor()
        print(f"elapsed {perf_counter() - started:.2f}s")
        return
    check_recurrence()
    print("exhaustive rational recurrence check passed", flush=True)
    primes = odd_primes(floor_exp(Q(EXACT_LOG)))
    assert exp(Q(BANDS[0][0])).hi < 4 * 10**18 * SCALE
    assert all(Q(previous[1]) == Q(following[0]) for previous, following in zip(BANDS, BANDS[1:]))
    failures = []
    for i, (start, end, step, grid, zp, yp, dp, counts) in enumerate(BANDS, 1):
        if args.bands is not None and i not in args.bands:
            continue
        h = Q(grid)
        cells = list(make_cells(start, end, Q(step), h, Q(zp), Q(yp), Q(dp)))
        assert cells[0].a == Q(start) and cells[-1].b == end
        assert all(left.b == right.a for left, right in zip(cells, cells[1:]))
        rows = band(cells, h, primes, counts)
        weakest_cell, weakest = min(rows, key=lambda row: row[1][0].lo)
        print(f"band {i} [{start},{end}] ({len(rows)} cells): "
              f"net >= {as_text(weakest[0])}, weakest left {as_text(I(weakest_cell.a), places=2)}", flush=True)
        for cell, values in rows:
            if values[0].lo <= 0:
                failures.append((i, cell.a, cell.b))
            if args.detail or values[0].lo <= 0:
                amounts = [as_text(x, j in (2, 4, 5, 6)) for j, x in enumerate(values)]
                print(f"  {as_text(I(cell.a), places=2)}..{as_text(I(cell.b), places=2)} "
                      f"z/y/k={cell.z}/{cell.y}/{cell.level} "
                      f"net/lower-over-V/weighted-over-V/V/squares/endpoints/AP {' '.join(amounts)}")
    print(f"elapsed {perf_counter() - started:.2f}s", flush=True)
    if failures:
        raise SystemExit(f"Nonpositive certified lower bound in {len(failures)} cells")


if __name__ == "__main__":
    main()
