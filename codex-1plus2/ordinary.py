"""A rigorous Chen ordinary-sieve budget on closed intervals in log N."""

from argparse import ArgumentParser
from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction as Q
from time import perf_counter

from bounds import I, SCALE, Interval, as_text, ceil_div, exp, exp_times
from finite import EXACT_LOG, PrimeBin, add_count_bin, add_gap_bin, floor_exp, odd_primes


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


class Sieve:
    """Accumulate the all-prime Rosser gap and count bounds in increasing cutoff."""

    def __init__(self, primes, h, capacity, max_bin):
        self.primes = primes
        self.h, self.capacity = h, capacity
        self.bins = [None] + [PrimeBin(primes, (j - 1) * h, j * h)
                              for j in range(1, max_bin + 1)]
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
        if g.b <= EXACT_LOG:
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
    half_upper: Interval
    squares: Interval
    end: Interval
    clearance: Interval
    lower_capacity: int


def evaluate(cell, sieve):
    """Bounds in units XV_N(z), where X=N/2 and V_N omits primes dividing N."""
    a, b, h, z, y = cell.a, cell.b, cell.h, cell.z, cell.y
    assert Q("42.83") <= a <= b and b < (z + 3 * y) * h
    assert 0 < z < y <= sieve.capacity and sieve.capacity * h <= a / 2
    assert z == sieve.z and h == sieve.h
    gaps, counts = sieve.gaps, sieve.counts
    v = Q(sieve.volume.lo, SCALE)
    assert v > 0

    # Preserve relative precision before multiplying by very large supports.
    precision = 10 ** (int(a) // 4 + 30)
    unit = exp_times(Q(27, 50) * a * precision / v, -a / 2).hi
    cap = sieve.capacity

    def cost(terms):
        return ceil_div(unit * terms, precision)

    chosen = max(range(z, cap + 1), key=lambda k: SCALE - gaps[1][k] - cost(counts[1][k]))
    lower = fixed(SCALE - gaps[1][chosen] - cost(counts[1][chosen]))

    upper_multipliers = [SCALE + gap for gap in gaps[0]]

    def upper(j, p_power, mass):
        n = sieve.bins[j].count_upper()
        return min(
            ceil_div(mass * upper_multipliers[k], SCALE) + cost(n * counts[0][k])
            for k in range(cap - p_power * j + 1)
        )

    ordinary_total = sum(upper(j, 1, sieve.bins[j].mass.hi) for j in range(z + 1, y + 1))
    half_upper = fixed(ceil_div(ordinary_total, 2))
    cutoff = cap // 2
    assert cutoff >= z
    square_total = sum(upper(j, 2, sieve.square_mass(j)) for j in range(z + 1, cutoff + 1))
    squares = fixed(square_total)

    # For q beyond the cutoff and odd m=N-t, the triangular weight over
    # q^2 | m is at most N/(4q^2)+1. The total +1 cost, prime powers of
    # the summand, and the unit complement use at most 3 L sqrt(N).
    tail = I(b / (2 * v)) * sieve.unsieved_square_tail(cutoff * h)
    endpoint = exp_times(6 * a / v, -a / 2)
    end = (tail + endpoint).upper()
    clearance = (lower - half_upper - squares - end).lower()
    return OrdinaryBudget(cell, sieve.volume, lower, half_upper, squares, end, clearance, chosen)


def budgets(primes, a, b, h, z_rates, y_rates):
    viable = set()
    cap = int(a / (2 * h))
    for z in z_rates:
        for y in y_rates:
            cell = Cell.from_exponents(a, b, h, z, y)
            if (cell.z + 3 * cell.y) * h > b and cell.z < cell.y:
                viable.add(cell)
    if not viable:
        raise ValueError("There is no cell with zy^3 > exp(b) on this grid.")
    sieve = Sieve(primes, h, cap, max(max(c.y for c in viable), cap // 2))
    for cell in sorted(viable, key=lambda c: (c.z, c.y)):
        sieve.advance(cell.z)
        yield evaluate(cell, sieve)


Z_RATES = tuple(Q(x) for x in (".08", ".0875", ".093", ".1", ".1075", ".115"))
Y_RATES = tuple(Q(x) for x in (".313", ".319", ".326", ".332", ".338"))
STARTS = ("42.83", "60", "80", "100", "125", "150", "175", "200", "218", "221", "222")


def format_row(record):
    c = record.cell
    return (
        f"[{float(c.a):.3f},{float(c.b):.3f}] "
        f"logz={float(c.h*c.z):.4f} logy={float(c.h*c.y):.4f} "
        f"K_-= {record.lower_capacity} Vlo={as_text(record.volume_lower)} "
        f"lower={as_text(record.lower)} half-upper={as_text(record.half_upper, True)} "
        f"squares={as_text(record.squares, True)} end={as_text(record.end, True)} "
        f"switch budget={as_text(record.clearance)}"
    )


def main():
    if not __debug__:
        raise SystemExit("Keep Python assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--starts", nargs="+", default=STARTS)
    parser.add_argument("--width", default=".17", help="width in log N")
    args = parser.parse_args()
    started = perf_counter()
    primes = odd_primes(floor_exp(Q(EXACT_LOG)))
    for left in args.starts:
        a = Q(left)
        h = Q(1, 16) if a < 60 else Q(1, 8)
        rs = budgets(primes, a, a + Q(args.width), h, Z_RATES, Y_RATES)
        print(format_row(max(rs, key=lambda r: r.clearance.lo)), flush=True)
    print(f"elapsed {perf_counter() - started:.2f}s")


if __name__ == "__main__":
    main()
