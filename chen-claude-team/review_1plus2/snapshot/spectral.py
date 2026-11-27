"""Chen conversion with one Mellin variable and two short character moments."""

from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from functools import cache
from itertools import groupby
from math import comb, isqrt
from time import perf_counter

from bounds import I, SCALE, Interval, as_text, ceil_div, exp, exp_times, log
from conductor import (
    deletion_moments, full_conductor_support, prime_spacing_with_bruntitchmarsh,
    relevant_sieve_primes, totient_ratio,
)
from conversion import (TripleMass, missing_factor, prime_moment_ceiling, survival_upper,
                        triple_mass)
from finite import EXACT_LOG, add_weighted_count_bin, floor_exp, harmonic_bin_error, odd_primes
from folded import folded_seeds, small_prime_block
from ordinary import PrimeGrid, Sieve, budgets, fixed, format_row
from smoothing import beta_kernel_moments, beta_log_mellin_bound, beta_moment_upper

DELTA = Q(1, 1000)   # Length of the log-average at the product boundary.
RAMP = Q(1, 100)     # Length of each log-ramp in the long prime window.


def ramp_widths(ramp):
    return ramp if isinstance(ramp, tuple) else (ramp, ramp)


@cache
def window_integral(first, last, ramp):
    lower, upper = ramp_widths(ramp)
    lo, hi = first - lower, last + upper
    area = log(last / first) + (hi / upper) * log(hi / last) - (lo / lower) * log(first / lo)
    return fixed(min(area.hi, log(hi / lo).hi))


@cache
def harmonics(a, b):
    """Upper bound for sum 1/p in a closed logarithmic interval."""
    assert Q("3.2") <= a <= b
    return (log(b / a) + harmonic_bin_error(a, b)).upper()


@dataclass(frozen=True)
class Family:
    factor: Q
    q_lo: Q
    q_hi: Q
    r_lo: Q
    r_hi: Q
    s_lo: Q
    s_hi: Q
    transition: Q = Q(0)

    @property
    def complementary_long(self):
        return self.transition > 0 and self.s_lo > self.r_hi

    def middle_bounds(self, lower_width=Q(0)):
        return self.r_lo - lower_width, self.r_hi + (self.transition or lower_width)

    def middle_widths(self, width):
        return (width, self.transition) if self.transition else width

    def last_widths(self, width, outer_width=None):
        upper = width if outer_width is None else outer_width
        if self.complementary_long:
            return self.transition, upper
        if self.transition:
            return width, self.transition
        return width if outer_width is None else (width, upper)


@dataclass(frozen=True)
class ProductProfile:
    coefficient: Q
    scale: Q
    normalization: Q
    mass: TripleMass


def product_profiles(primes, cell, grid, steps, beta_weight=False):
    assert 0 <= steps
    if beta_weight:
        yield ProductProfile(Q(1), Q(1), Q(1), triple_mass(primes, cell, grid, steps))
        return
    tick = Q(log(2).lo, SCALE) / cell.b
    assert steps * tick < 1
    for i in range(steps + 1):
        coefficient = 1 - steps * tick if i == 0 else tick
        scale = 1 - Q(1, 2)**i if i else Q(1)
        shift = log(scale)
        shift_lo = DELTA + Q(shift.lo, SCALE)
        shift_hi = DELTA + Q(shift.hi, SCALE)
        expanded = replace(cell, a=cell.a + shift_lo, b=cell.b + shift_hi)
        normalization = scale**2 * cell.a / min(cell.a, expanded.a)
        yield ProductProfile(coefficient, scale, normalization, triple_mass(primes, expanded, grid))


def families(cell, fractions, expansion=DELTA, transition=Q(0)):
    z, y = cell.z * cell.h, cell.y * cell.h
    b = cell.b + expansion
    assert b > z + 2 * y
    out = []
    last_q = min(y, b - 2 * y)
    breaks = [z] + [z + f * (last_q - z) for f in fractions] + [last_q]
    for left, right in zip(breaks, breaks[1:]):
        assert left < right
        small = (b - left) / 2
        large = b - left - y
        width = min(transition, (small - y) / 2)
        out.extend((Family(Q(1, 4), left, right, y, small, y, small, width),
                    Family(Q(1, 2), left, right, y, small, small + width, large, width)))
    if b > 3 * y:
        short0 = (b - y) / 2
        long0 = b - 2 * y
        width = min(transition, (short0 - y) / 2)
        out.extend((Family(Q(1, 6), y, short0 + width, y, short0, y, short0, width),
                    Family(Q(1, 2), y, short0 + width, y, short0, short0 + width, long0, width)))
    return out


def switch_groups(cell, fractions, expansion, transition, refinement):
    """Align first-factor breaks with the fine grid used for the principal terms."""
    step = cell.h / refinement
    z, y = cell.z * cell.h, cell.y * cell.h
    last_q = min(y, cell.b + expansion - 2 * y)
    breaks = {((z + f * (last_q - z)) // step) * step for f in fractions}
    aligned = tuple((brk - z) / (last_q - z) for brk in sorted(breaks) if z < brk < last_q)
    expanded = families(cell, aligned, expansion, transition)
    for (left, right), group in groupby(expanded, key=lambda f: (f.q_lo, f.q_hi)):
        zero_medium = left == y
        first = int(left / step)
        last = cell.y * refinement if zero_medium or right == last_q else int(right / step)
        yield tuple(group), (first, last), zero_medium


def smoothed_mass(cell, expanded, cutoff, profiles, refinement=1, beta_weight=False, long_ramp=RAMP,
                  q_bins=None, include_zero=True):
    """Majorize the local main term, in units X/L, before sifting factors."""
    b, h = cell.b, cell.h
    zl, yl = cell.z * h, cell.y * h
    fine_step = h / refinement
    first_q, last_q = (cell.z * refinement, cell.y * refinement) if q_bins is None else q_bins

    # For true one-medium triples only the first factor can be below z_s.
    centre = I(0)
    for profile in profiles:
        raw = profile.mass
        small_prime_cost = 0
        for j in range(first_q + 1, min(cutoff * refinement, last_q) + 1):
            x = exp(-(j - 1) * fine_step)
            small_prime_cost += (fixed(raw.one_medium[j]) * x / (1 - 2 * x)).hi
        medium = sum(raw.one_medium[first_q + 1:last_q + 1])
        zero = raw.zero_medium if include_zero else 0
        sharp = fixed(zero + ceil_div(medium + small_prime_cost, 2))
        centre += I(profile.coefficient * profile.normalization) * sharp

    # Complementary ramps partition the original mass at the short cap.
    # The r-sum in extra endpoint strips uses the moment at its least log.
    strips = I(0)
    expansion = Q(0) if beta_weight else DELTA
    top = cell.b + expansion
    for f in expanded:
        if f.complementary_long:
            continue
        strip = harmonics(f.s_lo - long_ramp, f.s_lo)
        if not f.transition and f.s_hi < top - f.q_lo - f.r_lo:
            strip += harmonics(f.s_hi, f.s_hi + long_ramp)
        strips += I(f.factor) * harmonics(f.q_lo, f.q_hi) * strip
    moment = 6 * beta_moment_upper(yl, b) if beta_weight else 2 * fixed(prime_moment_ceiling(yl))
    strips *= b * moment
    yrec = exp(-yl)
    repeats = I((Q(9, 2) if beta_weight else 6) * b) * yrec / (1 - yrec)
    zrec = exp(-zl)
    removal = 1 + zrec / (1 - 2 * zrec)
    return ((centre + (strips + repeats) * removal) * exp(2 * expansion)).upper()


def weighted_support(sieve, cap, cutoff, sigma, block=None, primitive=False):
    if block is None:
        begin, principal = 1, SCALE
        base = [[SCALE] * (cap + 1) for _ in range(2)]
        degrees = [[0] * (cap + 1) for _ in range(2)]
    else:
        head, primes = block
        begin = head + 1
        base, degrees, principal = folded_seeds(primes, cap, sigma, primitive)
    for j in range(begin, cutoff + 1):
        box = sieve.bins[j]
        if box.mass.hi == 0:
            continue
        stop = cap // j
        if sigma == 0:
            count = box.count_upper()
            coefficients = [comb(count, r) * SCALE for r in range(1, min(stop, count) + 1)]
        else:
            coefficients = [(e * exp((1 - sigma) * r * box.b)).hi
                            for r, e in enumerate(box.elementary(stop)[1:], 1)]
        base, degrees = add_weighted_count_bin(base, degrees, j, coefficients)
    return fixed(base[0][cap] - principal), fixed(degrees[0][cap]) * sieve.h


@cache
def zero_bins(radius, width):
    bins = []
    for n in range(512):
        t = radius + n * width
        bins.append((t.numerator, t.denominator, log(1 + t + width / 2).hi))
    return bins


def zero_interval_count(span, centre, alpha):
    """Count coefficient and logarithmic shift for a whole interval of zeros."""
    factor = (alpha**2 + (span / 2)**2) / (2 * alpha)
    offset = centre
    for extension in (2 * alpha, 3 * alpha, 4 * alpha, 5 * alpha):
        kernel = Q("3.14") - alpha / extension - alpha / (span + extension)
        integrated = (span + 2 * extension) / (2 * kernel)
        if integrated < factor:
            factor = integrated
            offset = centre + span / 2 + extension
    return factor, log(1 + offset / 4).hi


@cache
def wide_zero_bins(radius, width, alpha, cumulative=False):
    """Intervals of growing length, or centred counts at the cutoffs of a staircase."""
    rows = []
    if cumulative:
        start, stop = Q(0), radius
        while start < 4096:
            factor, shift = zero_interval_count(2 * stop, Q(0), alpha)
            rows.append((start.numerator, start.denominator, shift, factor))
            start, stop = stop, stop + max(width / 8, stop / 10)
        return rows, start - width

    x = radius
    while x < 4096:
        span = max(width, x / 5)
        factor, shift = zero_interval_count(span, x + span / 2, alpha)
        rows.append((x.numerator, x.denominator, shift, 2 * factor))
        x += span
    return rows, x - width


@cache
def zerokernel(a, b, radius, width, ramp=RAMP, alpha=Q(7, 10), mode="fixed"):
    """Coefficients of the log-linear bound for the sum over zeros."""
    lower_ramp, upper_ramp = ramp_widths(ramp)
    lo, hi = a - lower_ramp, b + upper_ramp
    zero = window_integral(a, b, ramp)
    first = I(2 / a).upper()
    jumps = (1 / lo + 1 / a) / lower_ramp + (1 / b + 1 / hi) / upper_ramp
    variation = lo * (1 / lo**2 - 1 / a**2) / lower_ramp + 1 / a**2 - 1 / b**2
    variation += hi * (1 / b**2 - 1 / hi**2) / upper_ramp
    second = I(jumps + variation).upper()
    endpoint_masses = tuple(I(t).hi for t in (1 / a, 1 / b, 1 / a - 1 / b))
    endpoint_variations = tuple(I(t).hi for t in (2 / (lower_ramp * lo), 2 * hi / (upper_ramp * b**2), 2 / a**2))
    factor = (alpha**2 + (width / 2)**2) / (2 * alpha)
    short = (zero * ((alpha**2 + radius**2) / (2 * alpha))).hi
    long = 0
    mult = 2 * factor
    if mode != "fixed":
        intervals, end = wide_zero_bins(radius, width, alpha, cumulative=mode == "cumulative")
    else:
        fixed_bins = zero_bins(radius, width)
        intervals = ((p, q, logarithm, mult) for p, q, logarithm in fixed_bins)
        end = radius + (len(fixed_bins) - 1) * width
    def envelope_at(p, q):
        if p == 0:
            return zero.hi
        envelope = min(zero.hi, ceil_div(first.hi * q, p), ceil_div(second.hi * q**2, p**2))
        pieces = sum(min(mass, ceil_div(variation * q, p))
                     for mass, variation in zip(endpoint_masses, endpoint_variations))
        return min(envelope, ceil_div(pieces * q, p))

    if mode == "cumulative":
        short = 0
        heights = [envelope_at(p, q) for p, q, _, _ in intervals]
        ledgers = ((left - right, shift, coefficient)
                   for left, right, (_, _, shift, coefficient) in zip(heights, heights[1:] + [0], intervals))
    else:
        ledgers = ((envelope_at(p, q), shift, coefficient) for p, q, shift, coefficient in intervals)
    for envelope, logarithm, coefficient in ledgers:
        assert envelope >= 0
        weighted = ceil_div(coefficient.numerator * envelope, coefficient.denominator)
        short += weighted
        long += ceil_div(weighted * logarithm, SCALE)
    tail_scale = (2 * factor / width) * second
    short_bound = fixed(short) + tail_scale / end
    long_bound = fixed(long) + tail_scale * ((log(end) + 1) / end + I((1 + width / 2) / (2 * end**2)))
    return short_bound.upper(), long_bound.upper()


@cache
def zero_count_constant(alpha):
    """Additive constant beside log(f*(|t|+4)) in the zero-bin count."""
    sigma = Q(1, 2) + alpha
    assert 1 < sigma <= 3
    # Bound the real zeta series below and its negative derivative above.
    end, delta = 64, sigma - 1
    zeta, minus_derivative = I(1), I(0)
    for n in range(2, end + 1):
        ln = log(n)
        weight = Interval(exp(-sigma * Q(ln.hi, SCALE)).lo, exp(-sigma * Q(ln.lo, SCALE)).hi)
        zeta += weight
        minus_derivative += weight * ln
    zeta += exp(-delta * Q(log(end + 1).hi, SCALE)) / delta
    minus_derivative += exp(-delta * Q(log(end).lo, SCALE)) * (log(end) / delta + 1 / delta**2)
    dirichlet = (minus_derivative.upper() / zeta.lower()).upper()
    digamma = Q(1, 6) / sigma**2
    return (2 * (dirichlet + digamma) - log(Q("6.28"))).upper()


@cache
def higher_prime_power_fee(first):
    """Charge exponents three and above with separate decreasing integral bounds."""
    cutoff = 24
    log_two = Q(log(2).lo, SCALE)
    total = I(0)
    for k in range(3, cutoff + 1):
        half = Q(k, 2)
        start = max(first / k, log_two)
        total += (exp(-half * start) + exp((1 - half) * start) / (half - 1)) / k
    first_tail = Q(cutoff + 1, 2)
    ratio = exp(-log_two / 2).upper()
    total += (1 + 2 / (first_tail - 1)) * exp(-first_tail * log_two) / ((cutoff + 1) * (1 - ratio))
    return total.upper()


@cache
def prime_sum_envelopes(b, first, last, ramp=RAMP):
    """Upper bounds C + D log(d) + F log(4 + |t|)."""
    lower_ramp, upper_ramp = ramp_widths(ramp)
    t, top = first - lower_ramp, last + upper_ramp
    assert t >= 8
    trivial = window_integral(first, last, ramp) * exp(-t / 2) / (1 - exp(-2 * t))
    powers = harmonics(t / 2, top / 2) / 2 + higher_prime_power_fee(t)
    omit_per_log = exp(-t / 2) / t
    answers = []
    choices = ((".7", ".5", "1"), (".7", ".32", "1.35"), (".7", ".44", "1.4"),
               (".9", ".48", "1.8"), ("1", ".5", "2"), ("1.25", ".65", "2.3"),
               ("1.35", ".65", "2.7"), ("1.6", ".8", "2.9"), ("2", ".9", "3.5"))
    for alpha, radius, width in (tuple(map(Q, row)) for row in choices):
        modes = ("fixed", "wide", "cumulative") if Q(".9") <= alpha <= Q("1.6") else ("fixed",)
        if alpha == Q(".7") and radius == Q(".44"):
            modes = ("fixed", "cumulative")
        for mode in modes:
            A, B = zerokernel(first, last, radius, width, ramp, alpha, mode)
            constant = zero_count_constant(alpha) * A + B + trivial + powers + b * omit_per_log
            answers.append((constant.positive().upper(), (A + omit_per_log).upper(), A))
    answers.sort(key=lambda row: (row[0].hi, row[2].hi))
    retained = []
    for row in answers:
        if not retained or row[2].hi < retained[-1][2].hi:
            retained.append(row)
    return tuple(retained)


@cache
def kernel_moments():
    """Mellin majorant integrated against the first log-frequency powers."""
    far = 2 / DELTA
    log_far = log(far)
    log_five = log(5)
    middle1 = log_far * log_far / 2 + 4 * (1 - 1 / far)
    moment0 = I(Q(5, 3)) + log_far
    moment1 = I(Q(2, 3)) * log_five + middle1 + log_far + 1 + 2 / far
    middle2 = log_far * log_far * log_far / 3 + 16
    high2 = log_far * log_far + 2 * log_far + 2 + (4 * log_far + 2) / far + Q(16, 3) / far**2
    moment2 = I(Q(2, 3)) * log_five * log_five + middle2 + high2
    return moment0.upper(), moment1.upper(), moment2.upper()


def spectral_integral(b, first, last, mass, log_moment, beta_weight=False, long_ramp=RAMP):
    """Integrate the prime bound against the Mellin kernel and support moments."""
    coeff_constant, coeff_log, _ = beta_kernel_moments() if beta_weight else kernel_moments()
    choices = []
    for constant, slope, freq in prime_sum_envelopes(b, first, last, long_ramp):
        fixed_fee = coeff_constant * constant + coeff_log * freq
        log_fee = coeff_constant * slope
        choices.append((fixed_fee * mass + log_fee * log_moment).hi)
    scale = I(1) if beta_weight else exp(3 * DELTA / 2)
    return (fixed(min(choices)) * scale / Q("3.14")).upper()


def double_spectral_integral(b, family, mass, log_moment, max_log, middle_ramp,
                             beta_weight=False, long_ramp=RAMP):
    """Integrate the product of two smooth prime sums."""
    m0, m1, m2 = beta_kernel_moments() if beta_weight else kernel_moments()
    second_log = max_log * log_moment
    choices = []
    for r0, rd, rt in prime_sum_envelopes(b, family.r_lo, family.r_hi, family.middle_widths(middle_ramp)):
        for s0, sd, st in prime_sum_envelopes(b, family.s_lo, family.s_hi, long_ramp):
            fixed_fee = m0 * r0 * s0 + m1 * (rt * s0 + r0 * st) + m2 * rt * st
            log_fee = m0 * (rd * s0 + r0 * sd) + m1 * (rd * st + rt * sd)
            squared_fee = m0 * rd * sd
            choices.append((fixed_fee * mass + log_fee * log_moment + squared_fee * second_log).hi)
    scale = I(1) if beta_weight else exp(3 * DELTA / 2)
    return (fixed(min(choices)) * scale / Q("3.14")).upper()


def middle_strip_roots(family, ramp):
    """Mean-square factors for the difference from the smooth middle window."""
    diagonal = spacing = I(0)
    strips = [(family.r_lo - ramp, family.r_lo)]
    if not family.transition:
        strips.append((family.r_hi, family.r_hi + ramp))
    for left, right in strips:
        mass = harmonics(left, right)
        width = (exp(right) - exp(left)).positive()
        diagonal += root_scaled(mass.hi * SCALE)
        spacing += root_scaled((mass * width / 2).hi * SCALE)
    return diagonal.upper(), spacing.upper()


def smoothed_spacing_integral(b, family, moments, q_roots, max_log, ramp, beta_weight,
                              use_spacings, sharp=False, long_ramp=RAMP):
    """Separate the middle diagonal from its off-diagonal and cap the latter by GRH."""
    r0, r1 = middle_square_roots(family, use_spacings, Q(0) if sharp else ramp)
    e0, e1 = middle_strip_roots(family, ramp) if sharp else (I(0), I(0))

    @cache
    def single(sigma):
        mass, degree = moments[sigma]
        return spectral_integral(b, family.s_lo, family.s_hi, mass, degree, beta_weight, long_ramp)

    @cache
    def double(sigma):
        mass, degree = moments[sigma]
        return double_spectral_integral(b, family, mass, degree, max_log, ramp, beta_weight, long_ramp)

    result = I(0)
    for sigma, q_scale in zip((Q(0), Q(1, 2)), q_roots):
        quarter = sigma + Q(1, 4)
        geometric = root_scaled((r1 * single(quarter)).hi * double(quarter).hi)
        off_diagonal = min((r1 * single(sigma + Q(1, 2))).hi, double(sigma).hi, geometric.hi)
        strip_fee = e1 * single(sigma + Q(1, 2))
        diagonal = fixed(max(r0.hi, e0.hi)) * single(sigma)
        result += q_scale * (diagonal + strip_fee + fixed(off_diagonal))
    return result.upper()


def middle_ramp_mass(cell, family, qmass, middle_ramp, beta_weight=False, long_ramp=RAMP):
    """Additional principal mass when the middle prime window is smoothed."""
    strip = harmonics(family.r_lo - middle_ramp, family.r_lo)
    first_long = family.s_lo - ramp_widths(long_ramp)[0]
    expansion = Q(0) if beta_weight else DELTA
    if not family.transition and family.r_hi < cell.b + expansion - family.q_lo - first_long:
        strip += harmonics(family.r_hi, family.r_hi + middle_ramp)
    zrec = exp(-cell.z * cell.h)
    removal = 1 + zrec / (1 - 2 * zrec)
    moment = (6 * beta_moment_upper(first_long, cell.b) if beta_weight
              else 2 * fixed(prime_moment_ceiling(first_long)))
    return (I(cell.b * family.factor) * qmass * strip * moment * removal * exp(2 * expansion)).upper()


def root_scaled(n):
    x = isqrt(n)
    return fixed(x + int(x * x < n))


@cache
def spacing_coefficient(first, last, prime_cap=None):
    """Upper coefficient of 1/d in the prime character mean square."""
    peak = log(4)
    peak_lower = last - Q(peak.hi, SCALE)
    peak_upper = last - Q(peak.lo, SCALE)
    total = I(0)
    left = first
    rightmost = last if prime_cap is None else prime_cap
    while left < rightmost:
        right = min(left + Q(1, 2), rightmost)
        if right <= peak_lower:
            t = right - last
            factor = (exp(t / 2) - exp(t)).positive()
        elif left >= peak_upper:
            t = left - last
            factor = (exp(t / 2) - exp(t)).positive()
        else:
            factor = I(Q(1, 4))
        total += harmonics(left, right) * factor
        left = right
    return (2 * exp(last) * total).upper()


def mean_square_roots(first, last, mass, use_spacings):
    diagonal = root_scaled(SCALE * mass.hi)
    off_diagonal = (mass * exp(last) / 2).hi
    if use_spacings:
        span_bound = (mass * (exp(last) - exp(first)).positive() / 2).hi
        off_diagonal = min(span_bound, spacing_coefficient(first, last).hi)
    return diagonal, root_scaled(SCALE * off_diagonal)


@cache
def tapered_coefficients(first, cap, width):
    """Diagonal and companion coefficients with a falling linear log ramp."""
    last = cap + width
    increase = (exp(width / 2) - 1) * (2 / width)
    effective_end = cap + 2 * Q(log(Q(increase.hi, SCALE)).hi, SCALE)
    spacing = spacing_coefficient(first, effective_end, prime_cap=cap)
    diagonal = harmonics(first, cap)
    step = width / 8
    top = 2 * exp(last / 2)
    for j in range(8):
        left = cap + j * step
        right = left + step
        height = (last - left) / width
        mass = harmonics(left, right)
        companions = (top - (last - left + 2) * exp(left / 2)).positive() * (2 / width)
        spacing += mass * height * exp(right / 2) * companions
        diagonal += mass * height**2
    return diagonal.upper(), spacing.upper()


def tapered_square_roots(first, cap, width, use_spacings):
    last = cap + width
    mass, spacing = tapered_coefficients(first, cap, width)
    original = mean_square_roots(first, last, harmonics(first, last), use_spacings)
    diagonal = root_scaled(mass.hi * SCALE)
    off_diagonal = root_scaled(spacing.hi * SCALE)
    return fixed(min(diagonal.hi, original[0].hi)), fixed(min(off_diagonal.hi, original[1].hi))


def middle_square_roots(family, use_spacings, lower_width=Q(0)):
    first, last = family.middle_bounds(lower_width)
    if family.transition:
        return tapered_square_roots(first, family.r_hi, family.transition, use_spacings)
    return mean_square_roots(first, last, harmonics(first, last), use_spacings)


def enumerated_short_window(primes, first, last):
    """Reciprocal mass and the companion integral for an enumerated prime window."""
    start = bisect_left(primes, floor_exp(first))
    end = bisect_right(primes, floor_exp(last))
    mass = roots = 0
    for p in primes[start:end]:
        mass += ceil_div(SCALE, p)
        roots += isqrt((SCALE**2 - 1) // p) + 1
    spacing = 2 * (exp(last / 2) * fixed(roots) - (end - start)).positive()
    return fixed(mass), spacing.upper()


def odd_window_length(first, last):
    return ((exp(last) - exp(first)) / 2 + 1).upper()


def averaged_conductor_integral(b, family, support, q_coefficients, r_coefficients, r_window,
                                strip_roots, beta_weight, ramp, long_ramp):
    """Use a large-sieve mean square on the same actual conductors as the switch."""
    q_diag, q_spacing = q_coefficients
    r_diag, r_spacing = r_coefficients
    e0, e1 = strip_roots
    q_length = odd_window_length(family.q_lo, family.q_hi)
    r_length = odd_window_length(*r_window)
    lower_ramp, upper_ramp = ramp_widths(long_ramp)
    s_first, s_last = family.s_lo - lower_ramp, family.s_hi + upper_ramp
    s_diag = harmonics(s_first, s_last)
    s_spacing = spacing_coefficient(s_first, s_last)
    s_length = odd_window_length(s_first, s_last)

    def band_fee(entry, unit_s, unit_r, unit_double):
        band = entry.band
        dispersion = entry.weight_per_modulus * (band.hi**2 / entry.common_divisor)

        def norm(diagonal, spacing, length):
            all_characters = band.mass * (diagonal + spacing / band.lo)
            primitive = band.diagonal_mass * diagonal + band.spacing_mass * spacing
            large_sieve = (dispersion + entry.weight_per_modulus * length) * diagonal
            bound = min(all_characters.hi, primitive.hi, large_sieve.hi)
            return root_scaled(bound * SCALE)

        q_norm = norm(q_diag, q_spacing, q_length)
        r_norm = norm(r_diag, r_spacing, r_length)
        middle = (r_norm * unit_s).hi
        if ramp is not None:
            s_norm = norm(s_diag, s_spacing, s_length)
            density = root_scaled(band.diagonal_mass.hi * SCALE)
            strips = e0 * density + e1 * root_scaled(band.spacing_mass.hi * SCALE)
            after_smoothing = min((s_norm * unit_r).hi, (density * unit_double).hi)
            middle = min(middle, (fixed(after_smoothing) + strips * unit_s).hi)
        return (q_norm * fixed(middle)).hi

    total = 0
    for entries in support.averaged_bands:
        t = Q(log(entries[0].band.hi).hi, SCALE)
        unit_s = spectral_integral(b, family.s_lo, family.s_hi, I(1), I(t), beta_weight, long_ramp)
        unit_r = unit_double = I(0)
        if ramp is not None:
            unit_r = spectral_integral(b, family.r_lo, family.r_hi, I(1), I(t),
                                       beta_weight, family.middle_widths(ramp))
            unit_double = double_spectral_integral(b, family, I(1), I(t), t, ramp, beta_weight, long_ramp)
        total_fee = band_fee(entries[0], unit_s, unit_r, unit_double)
        if len(entries) > 1:
            split_fee = sum(band_fee(entry, unit_s, unit_r, unit_double) for entry in entries[1:])
            total_fee = min(total_fee, split_fee)
        total += total_fee
    return fixed(total)


def full_conductor_integral(b, family, support, q_roots, r_roots, beta_weight,
                            use_spacings, middle_ramp=None, sharp_cap=None, primitive=False,
                            long_ramp=RAMP):
    """Take the conductor-dependent bound before charging all-prime bands."""
    assert middle_ramp is None or sharp_cap is None
    q0, q1 = q_roots
    r0, r1 = r_roots
    left, right = family.middle_bounds()
    if middle_ramp is not None:
        left, right = family.middle_bounds(middle_ramp)
        r0, r1 = middle_square_roots(family, use_spacings, middle_ramp)
    ramp = middle_ramp if sharp_cap is None else sharp_cap
    e0, e1 = middle_strip_roots(family, sharp_cap) if sharp_cap is not None else (I(0), I(0))
    short_primes = relevant_sieve_primes(support.primes, family.q_lo, family.q_hi)
    total = I(0)
    deletion_fee = I(0)
    q_diag, q_spacing = q0 * q0, q1 * q1
    r_diag, r_spacing = r0 * r0, r1 * r1
    q_span = (exp(family.q_hi) - exp(family.q_lo)).hi
    r_span = (exp(right) - exp(left)).hi
    q_continuous = spacing_coefficient(family.q_lo, family.q_hi)
    r_continuous = spacing_coefficient(left, right)
    for band in support.bands:
        t = Q(log(band.hi).hi, SCALE)
        degree = band.mass * t
        prime_fee = spectral_integral(b, family.s_lo, family.s_hi, band.mass, degree, beta_weight, long_ramp)
        ratio = totient_ratio(support.primes, band.hi)
        q_bt = prime_spacing_with_bruntitchmarsh(q_diag, q_continuous, band.hi, ratio)
        r_bt = prime_spacing_with_bruntitchmarsh(r_diag, r_continuous, band.hi, ratio)
        q_bound = fixed(min(q_spacing.hi, q_bt.hi))
        r_bound = fixed(min(r_spacing.hi, r_bt.hi))
        q_companions = Q(q_span, SCALE) // (2 * band.lo)
        r_companions = Q(r_span, SCALE) // (2 * band.lo)
        q_all = min((q_diag + q_bound / band.lo).hi, q_diag.hi * (1 + q_companions))
        r_all = min((r_diag + r_bound / band.lo).hi, r_diag.hi * (1 + r_companions))
        q_norm = root_scaled(q_all * SCALE)
        r_norm = root_scaled(r_all * SCALE)
        pair_fee = (r_norm * prime_fee).hi
        if ramp is not None:
            double = double_spectral_integral(b, family, band.mass, degree, t, ramp, beta_weight, long_ramp)
            strip_norm = e0 + e1 * root_scaled(I(1 / band.lo).hi * SCALE)
            pair_fee = min(pair_fee, (double + strip_norm * prime_fee).hi)
        charge = q_norm * fixed(pair_fee)
        if primitive:
            unit_fee = spectral_integral(b, family.s_lo, family.s_hi, I(1), I(t), beta_weight, long_ramp)
            diagonal = band.diagonal_mass
            spacing = band.spacing_mass
            q_square = min((band.mass * fixed(q_all)).hi,
                           (diagonal * q_diag + spacing * q_bound).hi)
            r_square = min((band.mass * fixed(r_all)).hi,
                           (diagonal * r_diag + spacing * r_bound).hi)
            primitive_pair = (root_scaled(r_square * SCALE) * unit_fee).hi
            if ramp is not None:
                unit_double = double_spectral_integral(b, family, I(1), I(t), t, ramp, beta_weight, long_ramp)
                diag_root = root_scaled(diagonal.hi * SCALE)
                strip = e0 * diag_root + e1 * root_scaled(spacing.hi * SCALE)
                primitive_pair = min(primitive_pair, (diag_root * unit_double + strip * unit_fee).hi)
            primitive_charge = root_scaled(q_square * SCALE) * fixed(primitive_pair)
            charge = fixed(min(charge.hi, primitive_charge.hi))
        total += charge
        if short_primes:
            raised, harmonic = deletion_moments(short_primes, band.hi)
            correction = raised * r0 + harmonic * root_scaled((r_spacing / band.lo).hi * SCALE)
            deletion_fee += correction * prime_fee
    if support.averaged_bands:
        averaged = averaged_conductor_integral(b, family, support, (q_diag, q_spacing), (r_diag, r_spacing),
                                               (left, right), (e0, e1), beta_weight, ramp, long_ramp)
        total = fixed(min(total.hi, averaged.hi))
    return (total + deletion_fee).upper()


@dataclass(frozen=True)
class Certificate:
    main: int
    endpoint: int
    remainder: int
    net: int
    double_smoothed: int
    hybrid_smoothed: int = 0
    full_families: int = 0

    @property
    def cost(self):
        return self.main + self.endpoint + self.remainder


def combine_certificates(components, clearance):
    main = sum(c.main for c in components)
    endpoint = sum(c.endpoint for c in components)
    remainder = sum(c.remainder for c in components)
    return Certificate(main, endpoint, remainder, clearance - main - endpoint - remainder,
                       sum(c.double_smoothed for c in components),
                       sum(c.hybrid_smoothed for c in components),
                       sum(c.full_families for c in components))


def conversion_cutoff(cap, ratio):
    assert ratio >= 3
    return min((cap - 1) // 3, int(cap / ratio))


def certificate(ordinary, sieve, cap, profiles, split, double_smooth=False, fold_small=None,
                ratio=Q(3), middle_ramp=RAMP, refinement=1, use_spacings=False, beta_log_terms=None,
                hybrid_spacings=False, full_conductors=False, primitive_moments=False, long_ramp=RAMP,
                average_conductors=False, long_upper_ramp=None, complementary_ramp=Q(0), separate_levels=False):
    cell = ordinary.cell
    a, b, h = cell.a, cell.b, cell.h
    cutoff = conversion_cutoff(cap, ratio)
    active_ramp = max(long_ramp, middle_ramp) if double_smooth else long_ramp
    assert cell.z <= cutoff and cutoff * h < cell.y * h - active_ramp
    beta_weight = beta_log_terms is not None
    expansion = Q(0) if beta_weight else DELTA
    if separate_levels:
        groups = switch_groups(cell, split, expansion, complementary_ramp, refinement)
    else:
        groups = ((families(cell, split, expansion, complementary_ramp), None, True),)
    sieve.advance(cutoff)
    volume_ratio = I(1)
    for j in range(cell.z + 1, cutoff + 1):
        volume_ratio = (volume_ratio * survival_upper(sieve.bins[j])).upper()
    deleted_volume = missing_factor(sieve.primes, cell, cutoff)
    volume_ratio = (volume_ratio * deleted_volume).upper()
    principal_multiplier = volume_ratio * fixed(SCALE + sieve.gaps[0][cap])

    if fold_small is None:
        block = None
        count0 = I(sieve.counts[0][cap] - 1)
        log0 = count0 * (cap * h)
    else:
        block = small_prime_block(sieve.primes, h, cutoff, fold_small)
        assert block[0] <= cell.z
        count0, log0 = weighted_support(sieve, cap, cutoff, Q(0), block, primitive_moments)
    count_half, log_half = weighted_support(sieve, cap, cutoff, Q(1, 2), block, primitive_moments)
    count1, log1 = weighted_support(sieve, cap, cutoff, Q(1), block, primitive_moments)
    if hybrid_spacings:
        assert double_smooth
        moments = {Q(0): (count0, log0), Q(1, 2): (count_half, log_half), Q(1): (count1, log1)}
        for sigma in (Q(1, 4), Q(3, 4)):
            moments[sigma] = weighted_support(sieve, cap, cutoff, sigma, block, primitive_moments)
    full_support = full_conductor_support(h, cap, cutoff, average_conductors) if full_conductors else None
    v = Q(ordinary.volume_lower.lo, SCALE)
    if beta_weight:
        normalization = 6 * a * beta_log_mellin_bound(b, beta_log_terms) / v
    else:
        mellin_scale = sum(p.coefficient * p.scale for p in profiles)
        normalization = 2 * a * mellin_scale / v

    def normalize(error):
        return exp_times(Q(error.hi, SCALE) * normalization, -a / 2).hi

    if beta_weight:
        endpoint = exp_times(6 * b / v, 2 * (cutoff * h - a)).hi
    else:
        endpoint = exp_times(2 * b / v, cutoff * h - a).hi

    def charge_group(group):
        windows, q_bins, include_zero = group
        main = (smoothed_mass(cell, windows, cutoff, profiles, refinement, beta_weight, long_ramp,
                             q_bins, include_zero) * principal_multiplier).hi
        combined = I(0)
        double_smoothed = hybrid_smoothed = full_families = 0
        for f in windows:
            outer_width = long_upper_ramp if f.s_hi == b + expansion - f.q_lo - f.r_lo else None
            sharp_long_ramp = f.last_widths(long_ramp, outer_width)
            smooth_long_ramp = f.last_widths(long_ramp)
            qmass = harmonics(f.q_lo, f.q_hi)
            exact_spacing = None
            if full_support is not None and f.q_hi <= sieve.bins[1].exact_log:
                exact_mass, exact_spacing = enumerated_short_window(sieve.primes, f.q_lo, f.q_hi)
                qmass = fixed(min(qmass.hi, exact_mass.hi))
            q0, qhalf = mean_square_roots(f.q_lo, f.q_hi, qmass, use_spacings)
            if exact_spacing is not None:
                qhalf = fixed(min(qhalf.hi, root_scaled(exact_spacing.hi * SCALE).hi))
            if f.transition and f.q_lo == f.r_lo:
                soft_q0, soft_qhalf = tapered_square_roots(f.q_lo, f.r_hi, f.transition, use_spacings)
                q0 = fixed(min(q0.hi, soft_q0.hi))
                qhalf = fixed(min(qhalf.hi, soft_qhalf.hi))
            r0, rhalf = middle_square_roots(f, use_spacings)
            diag = q0 * r0
            mixed = qhalf * r0 + q0 * rhalf
            off = qhalf * rhalf
            count = diag * count0 + mixed * count_half + off * count1
            log_count = diag * log0 + mixed * log_half + off * log1
            integral = spectral_integral(b, f.s_lo, f.s_hi, count, log_count, beta_weight, sharp_long_ramp)
            single_full = single_hybrid = False
            if hybrid_spacings:
                capped = smoothed_spacing_integral(b, f, moments, (q0, qhalf), cap * h,
                                                    middle_ramp, beta_weight, use_spacings,
                                                    sharp=True, long_ramp=sharp_long_ramp)
                if capped.hi < integral.hi:
                    integral = capped
                    single_hybrid = True
            if full_support is not None:
                direct = deleted_volume * full_conductor_integral(
                    b, f, full_support, (q0, qhalf), (r0, rhalf), beta_weight, use_spacings,
                    sharp_cap=middle_ramp if double_smooth else None, primitive=primitive_moments,
                    long_ramp=sharp_long_ramp)
                if direct.hi < integral.hi:
                    integral = direct
                    single_full = True
                    single_hybrid = False
            single = I(f.factor) * integral
            if double_smooth:
                q_count = q0 * count0 + qhalf * count_half
                q_log = q0 * log0 + qhalf * log_half
                pair = double_spectral_integral(b, f, q_count, q_log, cap * h, middle_ramp,
                                                beta_weight, smooth_long_ramp)
                used_hybrid = used_full = False
                if hybrid_spacings:
                    hybrid = smoothed_spacing_integral(b, f, moments, (q0, qhalf), cap * h,
                                                        middle_ramp, beta_weight, use_spacings,
                                                        long_ramp=smooth_long_ramp)
                    if hybrid.hi < pair.hi:
                        pair = hybrid
                        used_hybrid = True
                if full_support is not None:
                    direct = deleted_volume * full_conductor_integral(
                        b, f, full_support, (q0, qhalf), (r0, rhalf), beta_weight, use_spacings,
                        middle_ramp, primitive=primitive_moments, long_ramp=smooth_long_ramp)
                    if direct.hi < pair.hi:
                        pair = direct
                        used_hybrid = False
                        used_full = True
                double = I(f.factor) * pair
                extra = (middle_ramp_mass(cell, f, qmass, middle_ramp, beta_weight, smooth_long_ramp)
                         * principal_multiplier).hi
                if normalize(double) + extra < normalize(single):
                    combined += double
                    main += extra
                    double_smoothed += 1
                    hybrid_smoothed += int(used_hybrid)
                    full_families += int(used_full)
                    continue
            combined += single
            hybrid_smoothed += int(single_hybrid)
            full_families += int(single_full)
        remainder = normalize(combined)
        net = ordinary.clearance.lo - main - endpoint - remainder
        return Certificate(main, endpoint, remainder, net, double_smoothed, hybrid_smoothed, full_families)

    if separate_levels:
        return tuple(map(charge_group, groups))
    return charge_group(next(iter(groups)))


def main():
    if not __debug__:
        raise SystemExit("Keep Python assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    intervals = parser.add_mutually_exclusive_group()
    intervals.add_argument("--starts", nargs="+", default=("221.83",))
    intervals.add_argument("--cover", nargs=2, metavar=("LEFT", "RIGHT"))
    parser.add_argument("--width", default=".17")
    parser.add_argument("--z", default=".093")
    parser.add_argument("--y", default=".313")
    parser.add_argument("--theta", nargs="+", default=(".421", ".425", ".428", ".432", ".44"))
    parser.add_argument("--ordinary-level", default=".54")
    parser.add_argument("--ordinary-selberg", action="store_true")
    parser.add_argument("--ordinary-signed-squares", action="store_true",
                        help="test Selberg squares with exact conductor regrouping")
    parser.add_argument("--ordinary-pruned", action="store_true",
                        help="test bin-wise inclusion--exclusion stopping rules")
    parser.add_argument("--ordinary-pruned-min-log", type=Q, default=Q(8))
    parser.add_argument("--ordinary-primitive", action="store_true",
                        help="use primitive-character counts for quadratic progression costs")
    parser.add_argument("--ordinary-fold", type=int, choices=(7, 13, 19, 31, 43, 47))
    parser.add_argument("--grid-step")
    parser.add_argument("--exact-log", type=int, choices=(18, 19), default=EXACT_LOG)
    parser.add_argument("--split", nargs="*", default=(), help="relative breaks in the one-medium window")
    parser.add_argument("--prime-log-steps", type=int, default=0)
    parser.add_argument("--beta-weight", action="store_true", help="use the quadratic weight x(1-x)")
    parser.add_argument("--double-smooth", action="store_true")
    parser.add_argument("--hybrid-spacings", action="store_true", help="smooth and bound the middle off-diagonal")
    parser.add_argument("--full-conductors", action="store_true",
                        help="enumerate and group the finite switched support by conductor")
    parser.add_argument("--average-conductors", action="store_true",
                        help="also use large-sieve mean squares on the enumerated conductors")
    parser.add_argument("--primitive-moments", action="store_true",
                        help="use primitive character orthogonality after conductor grouping")
    parser.add_argument("--middle-ramp", default=str(RAMP))
    parser.add_argument("--long-ramp", default=str(RAMP), help="logarithmic ramp width of the long prime window")
    parser.add_argument("--long-upper-ramp", type=Q,
                        help="extend the upper ramp when the sharp product is already outside the support")
    parser.add_argument("--complementary-ramp", type=Q, default=Q(0),
                        help="maximum width for complementary ramps at the short-prime cap")
    parser.add_argument("--separate-levels", action="store_true",
                        help="select the switched sieve level for each first-prime bin")
    parser.add_argument("--fold-small", type=int, choices=(7, 13, 19, 31, 43, 47))
    parser.add_argument("--switch-ratio", default="3")
    parser.add_argument("--mass-refine", type=int, default=1)
    parser.add_argument("--prime-spacings", action="store_true")
    args = parser.parse_args()
    double_smooth = args.double_smooth or args.hybrid_spacings
    full_conductors = args.full_conductors or args.average_conductors
    width = Q(args.width)
    middle_ramp, long_ramp, ratio = Q(args.middle_ramp), Q(args.long_ramp), Q(args.switch_ratio)
    split = tuple(map(Q, args.split))
    assert min(width, middle_ramp, long_ramp) > 0 and ratio >= 3 and args.mass_refine > 0
    assert args.long_upper_ramp is None or args.long_upper_ramp > 0
    assert args.complementary_ramp >= 0
    breaks = (Q(0), *split, Q(1))
    assert all(a < b for a, b in zip(breaks, breaks[1:]))
    if args.cover:
        left, right = map(Q, args.cover)
        assert left < right
        n = ceil_div((right - left).numerator * width.denominator,
                     (right - left).denominator * width.numerator)
        cells = [(left + i * width, min(left + (i + 1) * width, right)) for i in range(n)]
        assert cells[0][0] == left and cells[-1][1] == right
        assert all(a < b for a, b in cells)
        assert all(first[1] == second[0] for first, second in zip(cells, cells[1:]))
    else:
        cells = [(Q(a), Q(a) + width) for a in args.starts]
    started = perf_counter()
    primes = odd_primes(floor_exp(Q(args.exact_log)))
    grids = {}
    margins = []

    def print_result(label, cutoff, result, levels=""):
        mode = f" double={result.double_smoothed}" if double_smooth else ""
        if args.hybrid_spacings:
            mode += f" hybrid={result.hybrid_smoothed}"
        if full_conductors:
            mode += f" full={result.full_families}"
        print(f"  theta={label} cutoff={cutoff} "
              f"main<={as_text(fixed(result.main), True)} "
              f"remainder<={as_text(fixed(result.remainder), True)} "
              f"endpoint<={as_text(fixed(result.endpoint), True)} "
              f"net>={as_text(fixed(result.net))}{mode}{levels}", flush=True)

    for a, b in cells:
        h = Q(args.grid_step) if args.grid_step else (Q(1, 16) if a < 60 else Q(1, 8))
        assert h > 0
        grid = grids.setdefault(h, PrimeGrid(primes, h, args.exact_log))
        ordinary = next(budgets(primes, a, b, h, (Q(args.z),), (Q(args.y),),
                                Q(args.ordinary_level), grid, selberg=args.ordinary_selberg,
                                fold_small=args.ordinary_fold, beta_weight=args.beta_weight,
                                signed_squares=args.ordinary_signed_squares, pruned=args.ordinary_pruned,
                                pruned_min_log=args.ordinary_pruned_min_log, primitive=args.ordinary_primitive))
        fine_step = h / args.mass_refine
        fine_cell = replace(ordinary.cell, h=fine_step, z=ordinary.cell.z * args.mass_refine,
                            y=ordinary.cell.y * args.mass_refine)
        fine_grid = grids.setdefault(fine_step, PrimeGrid(primes, fine_step, args.exact_log))
        profiles = tuple(product_profiles(primes, fine_cell, fine_grid, args.prime_log_steps, args.beta_weight))
        print(format_row(ordinary), flush=True)
        capacities = sorted((int(Q(theta) * a / h), Q(theta)) for theta in args.theta)
        largest = capacities[-1][0]
        sieve = Sieve(primes, h, largest, conversion_cutoff(largest, ratio), grid)
        cell_margins = []
        group_options = []
        for cap, theta in capacities:
            result = certificate(ordinary, sieve, cap, profiles, split, double_smooth=double_smooth,
                                 fold_small=args.fold_small, ratio=ratio, middle_ramp=middle_ramp,
                                 refinement=args.mass_refine, use_spacings=args.prime_spacings,
                                 beta_log_terms=args.prime_log_steps if args.beta_weight else None,
                                 hybrid_spacings=args.hybrid_spacings, full_conductors=full_conductors,
                                 primitive_moments=args.primitive_moments, long_ramp=long_ramp,
                                 average_conductors=args.average_conductors, long_upper_ramp=args.long_upper_ramp,
                                 complementary_ramp=args.complementary_ramp, separate_levels=args.separate_levels)
            if args.separate_levels:
                group_options.append(result)
                result = combine_certificates(result, ordinary.clearance.lo)
            cell_margins.append(result.net)
            print_result(f"{float(theta):.4f}", f"{float(conversion_cutoff(cap, ratio)*h):.4f}", result)
        if args.separate_levels:
            selected = [min(enumerate(options), key=lambda option: option[1].cost)
                        for options in zip(*group_options, strict=True)]
            mixed = combine_certificates(tuple(result for _, result in selected), ordinary.clearance.lo)
            levels = ",".join(f"{float(capacities[i][1]):.4f}" for i, _ in selected)
            cutoffs = ",".join(f"{float(conversion_cutoff(capacities[i][0], ratio)*h):.4f}" for i, _ in selected)
            print_result("mixed", cutoffs, mixed, f" levels={levels}")
            cell_margins.append(mixed.net)
        margins.append(max(cell_margins))
    if args.cover:
        failures = [cell for cell, margin in zip(cells, margins) if margin <= 0]
        if failures:
            raise SystemExit(f"Nonpositive lower margin on {len(failures)} cells: {failures}")
        print(f"PASS [{args.cover[0]}, {args.cover[1]}] on {n} closed cells. "
              f"Minimum margin {as_text(fixed(min(margins)))}.")
    print(f"elapsed {perf_counter() - started:.2f}s")


if __name__ == "__main__":
    main()
