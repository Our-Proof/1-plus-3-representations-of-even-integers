"""Check the all-interval product premise and the Dirichlet-GRH half-line."""

from fractions import Fraction as Q
from time import perf_counter

from bounds import I, SCALE, Interval, as_text, ceil_div, exp, exp_times, log, log_interval
from finite import BANDS, log_pnt_error, odd_primes, square_and_endpoint_fee


L0 = 12000
ALPHA, BETA, THETA = Q(3, 50), Q(17, 40), Q(47, 100)
RATIO_LEVEL = Q(23, 4)
PRE_SIEVE = 320
PRODUCT_END = 10**6
VOLUME_PRIME_LIMIT = 1000
VOLUME_FACTOR = Q(37, 50)
EPSILON = Q(1, 76)
C1 = C2 = 559


def gamma_interval():
    n = 100_000
    lower = sum(SCALE // j for j in range(1, n + 1))
    return Interval(lower - ceil_div(SCALE, n), lower + n) - log(n)


def product_bound(gamma):
    """Bound the oscillation of J(x) on [PRE_SIEVE,infinity)."""
    sum_corrections = I(0)
    exact_prefix = I(0)
    excluded_mertens = -log(Q(1, 2))
    log_primorial = I(0)
    threshold = -log_interval(log(PRE_SIEVE))
    minimum, maximum = threshold.lo, threshold.hi
    for p in odd_primes(PRODUCT_END):
        if p < PRE_SIEVE:
            excluded_mertens -= log(Q(p - 1, p))
            log_primorial += log(p)
            continue
        at_p = exact_prefix - log_interval(log(p))
        minimum = min(minimum, at_p.lo)
        exact_prefix -= log(Q(p - 2, p - 1))
        at_p = exact_prefix - log_interval(log(p))
        maximum = max(maximum, at_p.hi)
        sum_corrections += log(1 + Q(1, p * (p - 2)))

    at_end = exact_prefix - log_interval(log(PRODUCT_END))
    log_end_lower = Q(log(PRODUCT_END).lo, SCALE)
    assert log_end_lower > 2
    rho = log_pnt_error(log_end_lower).upper()
    # The inverse Mertens bound, converted from 1/p to 1/(p-1).
    center = gamma - excluded_mertens + sum_corrections
    lower = center + log_interval(1 - rho)
    upper = center + log_interval(1 + rho) + I(Q(1, PRODUCT_END - 1))
    width = max(maximum, at_end.hi, upper.hi) - min(minimum, at_end.lo, lower.lo)
    epsilon_needed = exp(Q(width, SCALE)) - 1
    assert epsilon_needed.hi < I(EPSILON).lo
    return epsilon_needed, log_primorial


def e2h(s):
    assert s >= 3
    return I(3 / s) * exp(2 - s)


def linear_sieve_constants(gamma):
    egamma = exp(Q(gamma.lo, SCALE))
    egamma = Interval(egamma.lo, exp(Q(gamma.hi, SCALE)).hi)
    f4 = egamma * log(3) / 2
    integral = I(0)
    for j in range(512):
        a = 2 + Q(j, 512)
        b = a + Q(1, 512)
        integral += log(b - 1) / (a * 512)
    # Only the upper endpoint is needed in F(4).
    F4_upper = (egamma / 2 * (1 + integral)).upper()
    assert F4_upper.hi < I("1.025").lo
    lower = (f4 - I(EPSILON * C2) * e2h(THETA / ALPHA)).lower()
    upper = (F4_upper + I(EPSILON * C1) * e2h(RATIO_LEVEL)).upper()
    assert 0 < lower.lo and f4.hi < SCALE and upper.hi < 2 * SCALE
    return lower, upper


def weighted_main_upper(c_upper):
    lam = 4 - 1 / BETA
    assert lam > 1
    result = I(0)
    count = 1024
    for j in range(count):
        a = ALPHA + (BETA - ALPHA) * j / count
        b = ALPHA + (BETA - ALPHA) * (j + 1) / count
        rho = log_pnt_error(a * L0) + log_pnt_error(b * L0)
        e = exp(-a * L0)
        mass = log(b / a) + rho + e / (1 - e)
        ratio = max(1, RATIO_LEVEL * ALPHA / (THETA - b))
        result += I((1 + EPSILON) * ratio * (1 - a / BETA)) * mass
    return (c_upper * result / lam).upper()


def verify_progression_constant():
    a = Q(BANDS[0][0])
    assert (I(3 * a + 10 + 30 / a) * exp(-a / 2)).hi < I(Q(1, 800)).lo
    assert (I("0.5375") * log(5) + I("5.3879")).hi < I(Q(43, 160) * a).lo


def volume_factor_lower(gamma):
    """Bound alpha*L*V(z) using the Mertens product and a finite Euler product."""
    product = 1 - I(Q(1, VOLUME_PRIME_LIMIT - 1))
    for p in odd_primes(VOLUME_PRIME_LIMIT):
        product *= 1 - I(Q(1, (p - 1)**2))
    mertens = 2 * exp(-Q(gamma.hi, SCALE)) * (1 - log_pnt_error(ALPHA * L0))
    assert mertens.lo > 0
    return (mertens * product).lower()


def main():
    if not __debug__:
        raise SystemExit("The verifier requires Python assertions to be enabled.")
    started = perf_counter()
    verify_progression_constant()
    assert BANDS[-1][1] == L0
    assert 0 < ALPHA < BETA < THETA < Q(1, 2) and THETA >= 2 * ALPHA
    assert 0 < EPSILON <= Q(1, 74)
    assert RATIO_LEVEL >= 4
    assert min(ALPHA, (THETA - BETA) / RATIO_LEVEL) * L0 * SCALE > log(PRE_SIEVE).hi
    assert ALPHA * L0 > 2 and (Q(1, 2) - THETA) * L0 > 2 and L0 > 8

    gamma = gamma_interval()
    eps_needed, log_primorial = product_bound(gamma)
    print(f"all-interval epsilon <= {as_text(eps_needed, True)}; "
          f"log Q <= {as_text(log_primorial, True)}", flush=True)

    delta = Q(1, 2) - THETA
    assert log_primorial.hi < delta * L0 * SCALE
    logz = ALPHA * L0
    volume = volume_factor_lower(gamma)
    assert volume.lo > I(VOLUME_FACTOR).hi
    print(f"alpha*L*V(z) >= {as_text(volume, places=14)}", flush=True)
    lower, upper = linear_sieve_constants(gamma)
    weighted = weighted_main_upper(upper)
    progression_exponent = Q(log_primorial.hi, SCALE) - delta * L0
    ap = exp_times(Q("2.16") * logz * L0 / VOLUME_FACTOR, progression_exponent)
    ex = exp(-logz)
    edges = I(logz / VOLUME_FACTOR) * (square_and_endpoint_fee(Q(L0)) + ex / (1 - ex))
    net = lower - weighted - ap - edges
    printed_margin = as_text(net)
    assert Q(printed_margin) * VOLUME_FACTOR / (2 * ALPHA) > Q("0.40")
    print(f"log N >= {L0}; lower >= {as_text(lower)}, weighted <= {as_text(weighted, True)}, "
          f"AP <= {as_text(ap, True)}, squares/endpoints <= {as_text(edges, True)}, "
          f"net >= {printed_margin} (units NV(z)/2)")
    print(f"elapsed {perf_counter() - started:.2f}s")


if __name__ == "__main__":
    main()
