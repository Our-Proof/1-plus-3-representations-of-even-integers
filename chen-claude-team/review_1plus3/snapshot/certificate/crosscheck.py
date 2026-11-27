"""Cross-check the first finite cell and the all-cutoff product bound.

The direct subset calculation and the multiplicative product calculation
are separate from the recurrence and logarithmic product certificate.
"""

from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN
from fractions import Fraction
from math import isqrt, prod
from time import perf_counter

from finite import BANDS, PrimeBin, SCALE, add_count_bin, add_gap_bin, make_cells


def first_cell():
    start, end, growth, h, z_rate, y_rate, d_rate, _ = BANDS[0]
    h = Fraction(h)
    cell = next(make_cells(start, end, Fraction(growth), h, Fraction(z_rate),
                           Fraction(y_rate), Fraction(d_rate)))
    assert h == Fraction(1, 16)
    down = Context(prec=70, rounding=ROUND_FLOOR)
    up = Context(prec=70, rounding=ROUND_CEILING)
    near = Context(prec=70, rounding=ROUND_HALF_EVEN)
    z = near.exp(Decimal(cell.z) / 16)
    limit = int(z.next_minus(near))
    assert limit == int(z.next_plus(near))
    primes = [p for p in range(3, limit + 1, 2)
              if all(p % d for d in range(3, isqrt(p) + 1, 2))]
    costs = {}
    for p in primes:
        estimate = near.ln(Decimal(p))
        lower = down.multiply(Decimal(16), estimate.next_minus(near))
        upper = up.multiply(Decimal(16), estimate.next_plus(near))
        lower = lower.to_integral_value(rounding=ROUND_CEILING)
        upper = upper.to_integral_value(rounding=ROUND_CEILING)
        assert lower == upper
        costs[p] = int(upper)

    cap = cell.level
    gaps = [[0] * (cap + 1) for _ in range(2)]
    counts = [[1] * (cap + 1) for _ in range(2)]
    for j in range(1, cell.z + 1):
        box = PrimeBin(primes, (j - 1) * h, j * h)
        coeffs = box.elementary(cap // j + 1)
        if len(coeffs) > 1:
            gaps = add_gap_bin(gaps, j, coeffs, box.survival_lower())
        counts = add_count_bin(counts, j, box.count_upper())

    primes.reverse()
    size = 1 << len(primes)
    denominator = prod(p - 1 for p in primes)
    volume_numerator = prod(p - 2 for p in primes)
    valid_capacities = 0
    for side in (0, 1):
        accepted = [[] for _ in range(cap + 1)]
        for mask in range(size):
            chosen = [p for i, p in enumerate(primes) if mask & (1 << i)]
            spent = threshold = 0
            for i, p in enumerate(chosen):
                if i % 2 == side:
                    threshold = max(threshold, spent + 3 * costs[p] + 1)
                spent += costs[p]
            need = max(threshold, spent)
            if need <= cap:
                sign = 1 if len(chosen) % 2 == 0 else -1
                mass = denominator // prod(p - 1 for p in chosen)
                accepted[need].append((mask, sign, mass))

        support = [0] * size
        numerator = count = 0
        for k, entries in enumerate(accepted):
            for mask, sign, mass in entries:
                support[mask] = sign
                numerator += sign * mass
                count += 1
            if side == 1 and k < cell.z:
                continue
            valid_capacities += 1
            assert count == counts[side][k]
            difference = numerator - volume_numerator
            if side == 1:
                difference = -difference
            assert 0 <= difference * SCALE <= gaps[side][k] * volume_numerator

            # The subset zeta transform evaluates the sieve on every possible
            # set of available prime factors using exact integer sums.
            values = support.copy()
            for i in range(len(primes)):
                bit = 1 << i
                for first in range(0, size, 2 * bit):
                    for mask in range(first, first + bit):
                        values[mask + bit] += values[mask]
            assert values[0] == 1
            if side == 0:
                assert min(values[1:]) >= 0
            else:
                assert max(values[1:]) <= 0

    print(f"first cell [{float(cell.a):.2f},{float(cell.b):.2f}]: "
          f"{len(primes)} primes, {size} subsets, {valid_capacities} signed capacities")
    print("direct support, main-term gap and pointwise checks passed")


def multiplicative_product():
    down = Context(prec=45, rounding=ROUND_FLOOR)
    up = Context(prec=45, rounding=ROUND_CEILING)
    near = Context(prec=45, rounding=ROUND_HALF_EVEN)
    cutoff, end = 320, 10**6
    flags = bytearray(b"\1") * (end + 1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(end) + 1):
        if flags[p]:
            flags[p * p::p] = bytes((end - p * p) // p + 1)

    one = Decimal(1)
    presieve_lo = presieve_hi = product_lo = product_hi = one
    correction_lo = correction_hi = one
    log_cutoff = near.ln(Decimal(cutoff))
    least = down.divide(one, log_cutoff.next_plus(near))
    greatest = up.divide(one, log_cutoff.next_minus(near))
    for p in range(2, end + 1):
        if not flags[p]:
            continue
        if p < cutoff:
            presieve_lo = down.multiply(presieve_lo, down.divide(Decimal(p - 1), Decimal(p)))
            presieve_hi = up.multiply(presieve_hi, up.divide(Decimal(p - 1), Decimal(p)))
            continue
        log_p = near.ln(Decimal(p))
        least = min(least, down.divide(product_lo, log_p.next_plus(near)))
        product_lo = down.multiply(product_lo, down.divide(Decimal(p - 1), Decimal(p - 2)))
        product_hi = up.multiply(product_hi, up.divide(Decimal(p - 1), Decimal(p - 2)))
        greatest = max(greatest, up.divide(product_hi, log_p.next_minus(near)))
        d = Decimal(p * (p - 2))
        correction_lo = down.multiply(correction_lo, down.add(one, down.divide(one, d)))
        correction_hi = up.multiply(correction_hi, up.add(one, up.divide(one, d)))

    log_end = near.ln(Decimal(end))
    least = min(least, down.divide(product_lo, log_end.next_plus(near)))
    greatest = max(greatest, up.divide(product_hi, log_end.next_minus(near)))
    rho = up.multiply(Decimal("0.00012"), log_end.next_plus(near))
    n = 200_000
    harmonic_lo = harmonic_hi = Decimal(0)
    for j in range(1, n + 1):
        harmonic_lo = down.add(harmonic_lo, down.divide(one, Decimal(j)))
        harmonic_hi = up.add(harmonic_hi, up.divide(one, Decimal(j)))
    log_n = near.ln(Decimal(n))
    gamma_lo = down.subtract(down.subtract(harmonic_lo, log_n.next_plus(near)),
                             up.divide(one, Decimal(n)))
    gamma_hi = up.subtract(harmonic_hi, log_n.next_minus(near))

    far_lo = down.multiply(near.exp(gamma_lo).next_minus(near), presieve_lo)
    far_lo = down.multiply(far_lo, correction_lo)
    far_lo = down.multiply(far_lo, down.subtract(one, rho))
    far_hi = up.multiply(near.exp(gamma_hi).next_plus(near), presieve_hi)
    far_hi = up.multiply(far_hi, correction_hi)
    far_hi = up.multiply(far_hi, near.exp(up.divide(one, Decimal(end - 1))).next_plus(near))
    far_hi = up.multiply(far_hi, up.add(one, rho))
    needed = up.subtract(up.divide(max(greatest, far_hi), min(least, far_lo)), one)
    assert needed < down.divide(one, Decimal(76))
    displayed = up.quantize(needed, Decimal("0.000000000001"))
    print(f"direct product check passed with epsilon <= {displayed}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("The verifier requires Python assertions to be enabled.")
    started = perf_counter()
    first_cell()
    multiplicative_product()
    print(f"elapsed {perf_counter() - started:.2f}s")
