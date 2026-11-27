"""Outward interval arithmetic for the 1+3 certificate (standard library only)."""

from dataclasses import dataclass
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN
from fractions import Fraction
from functools import cache


SCALE = 10**28
DOWN = Context(prec=60, rounding=ROUND_FLOOR)
UP = Context(prec=60, rounding=ROUND_CEILING)
NEAR = Context(prec=60, rounding=ROUND_HALF_EVEN)


def ceil_div(n, d):
    return -((-n) // d)


@dataclass(frozen=True, slots=True)
class Interval:
    lo: int
    hi: int

    @staticmethod
    def of(x):
        if isinstance(x, Interval):
            return x
        x = Fraction(x)
        n = x.numerator * SCALE
        return Interval(n // x.denominator, ceil_div(n, x.denominator))

    def __add__(self, other):
        other = Interval.of(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-Interval.of(other))

    def __rsub__(self, other):
        return Interval.of(other) - self

    def __mul__(self, other):
        other = Interval.of(other)
        endpoints = (self.lo * other.lo, self.lo * other.hi,
                     self.hi * other.lo, self.hi * other.hi)
        return Interval(min(endpoints) // SCALE, ceil_div(max(endpoints), SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = Interval.of(other)
        assert other.lo > 0
        lower = other.hi if self.lo >= 0 else other.lo
        upper = other.lo if self.hi >= 0 else other.hi
        return Interval(self.lo * SCALE // lower, ceil_div(self.hi * SCALE, upper))

    def positive(self):
        return Interval(max(0, self.lo), max(0, self.hi))

    def lower(self):
        return Interval(self.lo, self.lo)

    def upper(self):
        return Interval(self.hi, self.hi)


I = Interval.of


def _transcendental(left, right, name):
    left = Fraction(left)
    right = Fraction(right)
    a = DOWN.divide(Decimal(left.numerator), Decimal(left.denominator))
    b = UP.divide(Decimal(right.numerator), Decimal(right.denominator))
    # Decimal's exp and ln are correctly rounded to the nearest value. Their
    # adjacent representable values enclose the exact result at each endpoint.
    lo = Decimal(0) if name == "ln" and a == 1 else getattr(NEAR, name)(a).next_minus(NEAR)
    hi = Decimal(0) if name == "ln" and b == 1 else getattr(NEAR, name)(b).next_plus(NEAR)
    return Interval(I(lo).lo, I(hi).hi)


@cache
def exp(x):
    return _transcendental(x, x, "exp")


def exp_times(factor, exponent):
    """Enclose factor*exp(exponent) even when exp(exponent) is below 1/SCALE."""
    factor, exponent = Fraction(factor), Fraction(exponent)
    assert factor >= 0
    p, q = Decimal(factor.numerator), Decimal(factor.denominator)
    a, b = Decimal(exponent.numerator), Decimal(exponent.denominator)
    lo = NEAR.exp(DOWN.divide(a, b)).next_minus(NEAR)
    hi = NEAR.exp(UP.divide(a, b)).next_plus(NEAR)
    return Interval(I(DOWN.multiply(DOWN.divide(p, q), lo)).lo,
                    I(UP.multiply(UP.divide(p, q), hi)).hi)


@cache
def log(x):
    return _transcendental(x, x, "ln")


def log_interval(x):
    assert x.lo > 0
    return _transcendental(Fraction(x.lo, SCALE), Fraction(x.hi, SCALE), "ln")


def as_text(x, upper=False, places=9):
    """Print a directed endpoint without converting to floating point."""
    digits = 10**places
    value = ceil_div(x.hi * digits, SCALE) if upper else x.lo * digits // SCALE
    integer, residue = divmod(abs(value), digits)
    sign = "-" if value < 0 else ""
    return f"{sign}{integer}.{residue:0{places}d}"
