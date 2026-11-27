"""A rigorous Chen ordinary-sieve budget on closed intervals in log N."""

from argparse import ArgumentParser
from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from math import comb
from time import perf_counter

from bounds import I, SCALE, Interval, as_text, ceil_div, exp, exp_times
from finite import (
    EXACT_LOG, PrimeBin, add_count_bin, add_gap_bin, add_weighted_count_bin, floor_exp, odd_primes,
)
from folded import folded_seeds, small_prime_block
from ordinary_inclusion import choose_prefixes, prefix_conductor_moments
from ordinary_selberg import all_prime_squares, signed_square
from smoothing import beta_zero_bound, primitive_beta_offset


def fixed(x):
    """Convert a scaled integer to a point interval."""
    return Interval(x, x)


@dataclass(frozen=True)
class Cell:
    a: Q
    b: Q
    h: Q
    z: int
    y: int

    @classmethod
    def from_exponents(cls, a, b, h, z, y):
        return cls(a, b, h, int(z * a / h), int(y * a / h))


class PrimeGrid:
    def __init__(self, primes, h, exact_log=EXACT_LOG):
        self.primes, self.h = primes, h
        self.exact_log = exact_log
        self.boxes = [None]
        self.inverse_masses = {}

    def through(self, last):
        for j in range(len(self.boxes), last + 1):
            self.boxes.append(PrimeBin(self.primes, (j - 1) * self.h, j * self.h, self.exact_log))
        return self.boxes

    def inverse_mass(self, j):
        if j not in self.inverse_masses:
            box = self.through(j)[j]
            if box.b <= self.exact_log:
                left = bisect_right(self.primes, floor_exp(box.a))
                right = bisect_right(self.primes, floor_exp(box.b))
                value = sum(ceil_div(SCALE, p) for p in self.primes[left:right])
            else:
                value = box.mass.hi
            self.inverse_masses[j] = value
        return self.inverse_masses[j]


class Sieve:
    """Accumulate the all-prime Rosser gap and count bounds in increasing cutoff."""

    def __init__(self, primes, h, capacity, max_bin, grid=None):
        self.primes = primes
        self.h, self.capacity = h, capacity
        grid = PrimeGrid(primes, h) if grid is None else grid
        assert grid.h == h and grid.primes is primes
        self.bins = grid.through(max_bin)
        self.gaps = [[0] * (capacity + 1) for _ in range(2)]
        self.counts = [[1] * (capacity + 1) for _ in range(2)]
        self.volume = I(1)
        self.z = 0

    def advance(self, z):
        assert self.z <= z <= self.capacity
        for j in range(self.z + 1, z + 1):
            box = self.bins[j]
            coeffs = box.elementary(self.capacity // j + 1)
            if len(coeffs) > 1:
                survival = box.survival_lower()
                self.volume = (self.volume * survival).lower()
                self.gaps = add_gap_bin(self.gaps, j, coeffs, survival)
            self.counts = add_count_bin(self.counts, j, box.count_upper())
        self.z = z

    def square_mass(self, j):
        """Upper bound for sum 1/(p(p-1)) in the j-th box."""
        g = self.bins[j]
        if g.b <= g.exact_log:
            left = bisect_right(self.primes, floor_exp(g.a))
            right = bisect_right(self.primes, floor_exp(g.b))
            return sum(ceil_div(SCALE, p * (p - 1)) for p in self.primes[left:right])
        return (g.mass * exp(-g.a)).hi

    def unsieved_square_tail(self, t):
        """Upper bound for the sum of 1/p^2 over odd primes above exp(t)."""
        if t >= 13:
            e = exp(-t)
            return (e / (1 - e)).upper()
        cutoff = 10**6
        left = bisect_right(self.primes, floor_exp(t))
        right = bisect_right(self.primes, cutoff)
        head = sum(ceil_div(SCALE, p * p) for p in self.primes[left:right])
        return fixed(head + ceil_div(SCALE, cutoff))


@dataclass(frozen=True)
class OrdinaryBudget:
    cell: Cell
    volume_lower: Interval
    lower: Interval
    subtraction: Interval
    squares: Interval
    end: Interval
    clearance: Interval
    lower_capacity: int


def evaluate(cell, sieve, selberg=False, fold_small=None, beta_weight=False, direct_richert=False,
             signed_squares=False, pruned=False, pruned_min_log=Q(8), primitive=False):
    """Bounds in main-term units, with primes dividing N omitted from the volume."""
    a, b, h, z, y = cell.a, cell.b, cell.h, cell.z, cell.y
    assert Q("42.83") <= a <= b and b < (z + 3 * y) * h
    assert 0 < z < y <= sieve.capacity and sieve.capacity * h <= 3 * a / 5
    assert z == sieve.z and h == sieve.h
    gaps, counts = sieve.gaps, sieve.counts
    v = Q(sieve.volume.lo, SCALE)
    assert v > 0

    # Preserve relative precision before multiplying by very large supports.
    precision = 10 ** (int(a) // 4 + 30)
    cap = sieve.capacity
    normalization, maximum = (6, Q(1, 4)) if beta_weight else (2, Q(1))
    unit = exp_times(normalization * precision / v, -a / 2).hi
    if beta_weight:
        extra = exp_times(3 * b**2 + 30 * b + 50, -a / 2).hi
        coefficients = [beta_zero_bound(k * h) + extra for k in range(cap + 1)]
    else:
        coefficients = [I(max(Q("6.254"), Q(".5375") * k * h) + b / 800).hi
                        for k in range(cap + 1)]
    primitive = primitive and beta_weight
    if primitive:
        primitive_offset = primitive_beta_offset()
        primitive_slope = I(Q(50, 193)).hi

    def cost(terms, k):
        return ceil_div(unit * coefficients[k] * terms, SCALE * precision)

    upper_multipliers = [SCALE + gap for gap in gaps[0]]
    selberg_terms = ()
    if selberg:
        last_radius = min(z, int(Q(13) / h))
        selberg_terms = tuple(tuple(((main / v).hi, support.hi)
                                    for main, support in row)
                              for row in all_prime_squares(h, last_radius))
    grouped_squares = ()
    if signed_squares:
        radii = (7, 9, 11, 14, 17, 21, 26, 32, 40, 50, 62, 78, 98, 123, 154, 192, 240, 300, 375, 470, 590)
        prime_limit = floor_exp(min(z * h, Q(7)))
        choices = (signed_square(r, min(r, prime_limit), taper)
                   for r in radii for taper in (Q(0), Q(1, 2), Q(1)))
        grouped_squares = tuple((square, (fixed(square.principal) / v).hi) for square in choices)
    pruned_primes = ()
    if pruned and z * h <= 6:
        pruned_primes = tuple(sieve.primes[:bisect_right(sieve.primes, floor_exp(z * h))])

    @cache
    def deleted_chain_fees(prime_count, count):
        extra_chains = exp_times(maximum * b * max(0, prime_count - 16), -a / 2).hi
        removal = exp_times(maximum * normalization * b * prime_count * count / v, -a).hi
        return extra_chains, removal
    folded_counts = folded_degrees = folded_lower = folded_lower_degrees = None
    primitive_counts = primitive_degrees = None
    if fold_small is not None:
        head, block = small_prime_block(sieve.primes, h, z, fold_small)
        assert len(block) <= 16
        folded, degrees, _ = folded_seeds(block, cap, Q(0))
        if primitive:
            primitive_folded, primitive_degree, _ = folded_seeds(block, cap, Q(0), primitive=True)
        for j in range(head + 1, z + 1):
            count = sieve.bins[j].count_upper()
            if beta_weight:
                weights = [comb(count, r) * SCALE for r in range(1, min(cap // j, count) + 1)]
                folded, degrees = add_weighted_count_bin(folded, degrees, j, weights)
                if primitive:
                    primitive_folded, primitive_degree = add_weighted_count_bin(
                        primitive_folded, primitive_degree, j, weights)
            else:
                folded = add_count_bin(folded, j, count)
        folded_counts = folded[0]
        if beta_weight:
            folded_degrees = degrees[0]
            folded_lower, folded_lower_degrees = folded[1], degrees[1]
            degree_coefficient = I(Q(50, 193) * h).hi
            base_coefficient = I(Q(3, 5)).hi + extra
            if primitive:
                primitive_counts, primitive_degrees = primitive_folded[0], primitive_degree[0]
        removed_prime_fee = maximum * normalization * b * len(block) / v

    def lower_bound(k):
        charge = cost(counts[1][k], k)
        if folded_lower is not None:
            by_level = coefficients[k] * folded_lower[k]
            by_moment = base_coefficient * folded_lower[k] + degree_coefficient * folded_lower_degrees[k]
            folded_charge = ceil_div(unit * min(by_level, by_moment), SCALE**2 * precision)
            charge = min(charge, folded_charge)
        return SCALE - gaps[1][k] - charge

    chosen = max(range(z, cap + 1), key=lower_bound)
    lower = fixed(lower_bound(chosen))

    def upper(j, p_power, mass):
        n = sieve.bins[j].count_upper()
        occupied = p_power * j
        remaining = cap - occupied
        if primitive:
            least = (j - 1) * h
            pole = Q(3, 5) * exp(-p_power * least) / (1 - exp(-least))
            primitive_base = (I(Q(50, 193) * occupied * h + primitive_offset) + pole).positive().hi + extra
        bound = min(
            (ceil_div(mass * upper_multipliers[k], SCALE)
             + cost(n * counts[0][k], k + occupied))
            for k in range(remaining + 1)
        )
        for k, squares in enumerate(selberg_terms[:remaining // 2 + 1]):
            for principal, support in squares:
                fee = ceil_div(unit * coefficients[occupied + 2 * k] * n * support,
                               SCALE**2 * precision)
                bound = min(bound, ceil_div(mass * principal, SCALE) + fee)
        if grouped_squares or pruned_primes:
            largest_log = occupied * h
            if beta_weight:
                least_log = p_power * (j - 1) * h
                log_slope = I(Q(50, 193)).hi
                base = beta_zero_bound(largest_log, least_log) + extra
            else:
                log_slope = I(Q(".5375")).hi
                base = coefficients[occupied]
            def grouped_fee(log_level, support_mass, log_mass, prime_count):
                modulus_log = largest_log + log_level
                if beta_weight:
                    total = beta_zero_bound(modulus_log) + extra
                else:
                    total = I(max(Q("6.254"), Q(".5375") * modulus_log) + b / 800).hi
                by_level = total * support_mass
                by_moment = base * support_mass + log_slope * log_mass
                extra_chains, deletion = deleted_chain_fees(prime_count, n)
                energy = min(by_level, by_moment) + extra_chains * support_mass
                return ceil_div(unit * n * energy, SCALE**2 * precision) + deletion

            for square, principal in grouped_squares:
                if largest_log + square.log_level > cap * h:
                    break
                fee = grouped_fee(square.log_level, square.mass, square.log_mass, square.primes)
                bound = min(bound, ceil_div(mass * principal, SCALE) + fee)
            if pruned_primes and largest_log >= pruned_min_log and mass > 0 and n > 0:
                level = floor_exp(min(remaining * h, Q(13)))
                for divisor in (1, 2, 4, 8):
                    denominator = divisor * SCALE * precision
                    fixed_fee = ceil_div(unit * n * base, denominator)
                    log_fee = ceil_div(unit * n * log_slope, denominator)
                    gap, tree = choose_prefixes(pruned_primes, level, mass, fixed_fee, log_fee)
                    moments = prefix_conductor_moments(pruned_primes, tree)
                    rounded_level = min(remaining * h, Q(moments.log_level, SCALE))
                    fee = grouped_fee(rounded_level, moments.absolute, moments.log_absolute, len(pruned_primes))
                    if primitive:
                        chains, deletion = deleted_chain_fees(len(pruned_primes), n)
                        energy = (primitive_base + chains) * moments.primitive + primitive_slope * moments.log_primitive
                        fee = min(fee, ceil_div(unit * n * energy, SCALE**2 * precision) + deletion)
                    bound = min(bound, ceil_div(mass * (SCALE + gap), SCALE) + fee)
        if folded_counts is not None:
            deletion = exp_times(removed_prime_fee * n, -a).hi
            q_coefficient = None
            if folded_degrees is not None:
                least_log = p_power * (j - 1) * h
                q_coefficient = beta_zero_bound(occupied * h, least_log) + extra

            def folded_energy(k):
                cost_at_level = coefficients[occupied + k] * folded_counts[k]
                if q_coefficient is None:
                    return cost_at_level
                cost_by_moment = q_coefficient * folded_counts[k] + degree_coefficient * folded_degrees[k]
                best = min(cost_at_level, cost_by_moment)
                if primitive_counts is not None:
                    primitive_cost = primitive_base * primitive_counts[k] + degree_coefficient * primitive_degrees[k]
                    best = min(best, primitive_cost)
                return best

            folded_bound = min(
                ceil_div(mass * upper_multipliers[k], SCALE)
                + ceil_div(unit * n * folded_energy(k), SCALE**2 * precision)
                for k in range(remaining + 1)
            )
            bound = min(bound, deletion + folded_bound)
        return bound

    upper_bins = (upper(j, 1, sieve.bins[j].mass.hi) for j in range(z + 1, y + 1))
    if direct_richert:
        denominator = 3 - b / (y * h)
        assert denominator > 0
        total = sum(ceil_div(value * (y - j + 1) * denominator.denominator,
                             y * denominator.numerator)
                    for j, value in enumerate(upper_bins, z + 1))
        subtraction = fixed(total)
    else:
        subtraction = fixed(ceil_div(sum(upper_bins), 2))
    cutoff = cap // 2
    assert cutoff >= z
    square_total = sum(upper(j, 2, sieve.square_mass(j)) for j in range(z + 1, cutoff + 1))
    squares = fixed(square_total)

    # On odd multiples of q^2, the weight sum is at most its integral
    # times N/(2q^2), plus its maximum. Pay that maximum for the
    # endpoint, prime-power chains, and sampling errors.
    tail = I(b / (2 * v)) * sieve.unsieved_square_tail(cutoff * h)
    endpoint = exp_times(3 * maximum * normalization * a / v, -a / 2)
    end = (tail + endpoint).upper()
    clearance = (lower - subtraction - squares - end).lower()
    return OrdinaryBudget(cell, sieve.volume, lower, subtraction, squares, end, clearance, chosen)


def budgets(primes, a, b, h, z_rates, y_rates, level=Q(".54"), grid=None,
            selberg=False, fold_small=None, beta_weight=False, direct_richert=False, signed_squares=False,
            pruned=False, pruned_min_log=Q(8), primitive=False):
    viable = set()
    cap = int(level * a / h)
    for z in z_rates:
        for y in y_rates:
            cell = Cell.from_exponents(a, b, h, z, y)
            if direct_richert and (3 * cell.y * h <= b or cell.y > cap):
                continue
            if (cell.z + 3 * cell.y) * h > b and cell.z < cell.y:
                viable.add(cell)
    if not viable:
        raise ValueError("There is no cell with zy^3 > exp(b) on this grid.")
    sieve = Sieve(primes, h, cap, max(max(c.y for c in viable), cap // 2), grid)
    for cell in sorted(viable, key=lambda c: (c.z, c.y)):
        sieve.advance(cell.z)
        yield evaluate(cell, sieve, selberg, fold_small, beta_weight, direct_richert,
                       signed_squares, pruned, pruned_min_log, primitive)


Z_RATES = tuple(Q(x) for x in (".08", ".0875", ".093", ".1", ".1075", ".115"))
Y_RATES = tuple(Q(x) for x in (".313", ".319", ".326", ".332", ".338"))
STARTS = ("42.83", "60", "80", "100", "125", "150", "175", "200", "218", "221", "222")


def format_row(record, direct_richert=False):
    c = record.cell
    subtraction = "Richert upper" if direct_richert else "half-upper"
    margin = "direct margin" if direct_richert else "switch budget"
    return (
        f"[{float(c.a):.3f},{float(c.b):.3f}] "
        f"logz={float(c.h*c.z):.4f} logy={float(c.h*c.y):.4f} "
        f"K_-= {record.lower_capacity} Vlo={as_text(record.volume_lower)} "
        f"lower={as_text(record.lower)} {subtraction}={as_text(record.subtraction, True)} "
        f"squares={as_text(record.squares, True)} end={as_text(record.end, True)} "
        f"{margin}={as_text(record.clearance)}"
    )


def main():
    if not __debug__:
        raise SystemExit("Keep Python assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--starts", nargs="+", default=STARTS)
    parser.add_argument("--width", default=".17", help="width in log N")
    parser.add_argument("--ordinary-selberg", action="store_true")
    parser.add_argument("--ordinary-signed-squares", action="store_true",
                        help="test Selberg squares with exact conductor regrouping")
    parser.add_argument("--ordinary-pruned", action="store_true",
                        help="test bin-wise inclusion--exclusion stopping rules")
    parser.add_argument("--ordinary-pruned-min-log", type=Q, default=Q(8))
    parser.add_argument("--ordinary-primitive", action="store_true",
                        help="use primitive-character counts for quadratic progression costs")
    parser.add_argument("--ordinary-fold", type=int, choices=(7, 13, 19, 31, 43, 47))
    parser.add_argument("--direct-richert", action="store_true", help="test the ordinary sieve with the P2 Richert weight")
    parser.add_argument("--beta-weight", action="store_true", help="use the quadratic weight x(1-x)")
    parser.add_argument("--z-rates", nargs="+", type=Q, default=Z_RATES)
    parser.add_argument("--y-rates", nargs="+", type=Q, default=Y_RATES)
    parser.add_argument("--level", type=Q, default=Q(".54"))
    args = parser.parse_args()
    started = perf_counter()
    primes = odd_primes(floor_exp(Q(EXACT_LOG)))
    grids = {}
    for left in args.starts:
        a = Q(left)
        h = Q(1, 16) if a < 60 else Q(1, 8)
        grid = grids.setdefault(h, PrimeGrid(primes, h))
        rs = budgets(primes, a, a + Q(args.width), h, args.z_rates, args.y_rates, args.level, grid,
                     selberg=args.ordinary_selberg, fold_small=args.ordinary_fold,
                     beta_weight=args.beta_weight, direct_richert=args.direct_richert,
                     signed_squares=args.ordinary_signed_squares, pruned=args.ordinary_pruned,
                     pruned_min_log=args.ordinary_pruned_min_log, primitive=args.ordinary_primitive)
        print(format_row(max(rs, key=lambda r: r.clearance.lo), args.direct_richert), flush=True)
    print(f"elapsed {perf_counter() - started:.2f}s")


if __name__ == "__main__":
    main()
