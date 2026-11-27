"""Certify distinct even integers c*p using Dusart (6.7) at two endpoints."""
from math import isqrt

SCALE = 1 << 72
MAX_C = 10**6
FIRST = 4 * 10**18 + 2**23 + 2
LAST = 401 * 10**16
OTHER_MODULI = (2310, 170170, 102102, 72930, 2730)


def ceil_div(n, d):
    return -(-n // d)


def log_ratio_bounds(n, d):
    """Scaled bounds for 2*atanh(n/d), with 0 <= n/d <= 1/3."""
    assert 0 <= 3*n <= d
    num, den = n, d
    square_n, square_d = n*n, d*d
    lower = 0
    for j in range(1, 24, 2):
        lower += 2*SCALE*num // (j*den)
        num *= square_n
        den *= square_d
    # Twelve floors cost at most twelve units. The tail is bounded by
    # 2*(1/3)^25/(25*(1-1/9)).
    return lower, lower + 12 + ceil_div(9*SCALE, 100 * 3**25)


LOG_TWO = log_ratio_bounds(1, 3)


def log_bounds(x):
    k = x.bit_length() - 1
    unit = 1 << k
    low, high = log_ratio_bounds(x-unit, x+unit)
    return low + k*LOG_TWO[0], high + k*LOG_TWO[1]


def pi_bounds(x):
    assert x > 2_953_652_287
    low, high = log_bounds(x)
    numer = x*SCALE*(high**2 + high*SCALE + 2*SCALE**2)
    upper_numer = x*SCALE*(500*low**2 + 500*low*SCALE + 1167*SCALE**2)
    return numer // high**3, ceil_div(upper_numer, 500*low**3)


def main():
    prime = bytearray([1]) * MAX_C
    prime[:2] = bytes(2)
    for p in range(2, isqrt(MAX_C-1)+1):
        if prime[p]:
            prime[p*p::p] = bytes((MAX_C-1-p*p)//p+1)
    total = coeffs = 0
    for c in range(2, MAX_C+1, 2):
        if c != 2 and not prime[c-1]:
            continue
        if any(c % modulus == 0 for modulus in OTHER_MODULI):
            continue
        before = (FIRST-1)//c
        assert before > MAX_C
        count = pi_bounds(LAST//c)[0] - pi_bounds(before)[1]
        assert count > 0
        total += count
        coeffs += 1
    print(f"coefficients={coeffs} distinct_targets_at_least={total}")


if __name__ == "__main__":
    main()
