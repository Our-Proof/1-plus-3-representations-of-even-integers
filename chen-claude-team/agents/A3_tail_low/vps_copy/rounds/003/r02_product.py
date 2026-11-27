"""Independently bound every ordered Euler product with p > 5,000,000."""
from decimal import Decimal as D, getcontext
from math import isqrt

getcontext().prec = 60
T, S = 5_000_000, 32_000_000
scale = 1 << 100
step = 2048


def odd_primes_above_cutoff():
    root = isqrt(S)
    small = bytearray([1]) * (root + 1)
    for p in range(2, isqrt(root) + 1):
        if small[p]:
            small[p * p::p] = bytes((root - p * p) // p + 1)
    divisors = [p for p in range(3, root + 1, 2) if small[p]]
    for start in range(T + 1, S, 1 << 19):
        stop = min(start + (1 << 19), S)
        size = (stop - start + 1) // 2
        segment = bytearray([1]) * size
        for p in divisors:
            first = max(p * p, ((start + p - 1) // p) * p)
            if first % 2 == 0:
                first += p
            index = (first - start) // 2
            if index < size:
                segment[index::p] = bytes((size - 1 - index) // p + 1)
        for i, flag in enumerate(segment):
            if flag:
                yield start + 2 * i


def coefficients(a):
    x = D(a)
    log_x = x.ln()
    f = log_x.ln()
    slope = 1 / (x * log_x)
    quadratic = -(log_x + 1) / (2 * (x * log_x) ** 2)
    return [int(value * scale) for value in (f, slope, quadratic)]


# log(log x) approximated at the left grid point by a quadratic. Its
# third derivative lies between 0 and 1/x^3, for x >= T. The scaled
# coefficient rounding costs at most 2(1+step+step^2) units.
anchor = -1
peak = int(D(T).ln().ln() * scale)
low_sum = 0
max_drop = 0
count = 0
for p in odd_primes_above_cutoff():
    a = T + (p - T) // step * step
    if a != anchor:
        c0, c1, c2 = coefficients(a)
        anchor = a
    h = p - a
    loglog = c0 + h * (c1 + h * c2)
    peak = max(peak, loglog - low_sum)
    d = p - 2
    # Lower bound on scale*log(1+1/d) by the two-term alternating series.
    denom = 2 * d * d
    low_sum += scale // d - (scale + denom - 1) // denom
    max_drop = max(max_drop, peak - (loglog - low_sum))
    count += 1

# Per cumulative mass, total discarded cubic remainder is bounded using
# all integers above T; two fixed-point roundings per prime add < 2S/scale.
f_error = D(step) ** 3 / (6 * D(T) ** 3) + D(2 * (1 + step + step**2)) / scale
sum_error = 1 / (6 * D(T - 2) ** 2) + D(2 * S) / scale
finite = D(max_drop) / scale + 2 * (f_error + sum_error)
# If the upper endpoint exceeds S, use JS Lemma 3.2 for lower E(w),
# BJS Lemma 16 or JS Lemma 3.2 for upper E(z), and telescope the excess
# Euler logs over integers >= T. This covers crossing and both-tail pairs.
upper_E = max(2 / (D(S).sqrt() * D(S).ln()), D('0.000006836') / D(10**12).ln())
tail = upper_E + D('0.000002964') / D(T).ln() + 2 / D(T - 2)
cap = (1 + 1 / D(41219)).ln()
for name, value in [('count', count), ('finite', finite), ('tail', tail), ('allowed', cap)]:
    print(name, value)
assert max(finite, tail) + D('1e-16') < cap
