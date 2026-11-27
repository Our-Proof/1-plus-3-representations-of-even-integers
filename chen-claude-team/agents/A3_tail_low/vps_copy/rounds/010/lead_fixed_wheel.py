"""Uniform lower counts for two linear forms with two forbidden classes per odd prime."""
from functools import lru_cache
from math import gcd, isqrt

# The table below costs 35^3 elementary updates. Translate one of the
# forbidden classes to zero and use the Chinese remainder theorem for the other.
def wheel_extrema(modulus):
    lower = [modulus] * (modulus + 1)
    upper = [0] * (modulus + 1)
    units = [gcd(k, modulus) == 1 for k in range(modulus)]
    for d in range(1, modulus):
        if gcd(d, modulus) != 1:
            continue
        ok = [int(units[k] and units[(k-d) % modulus]) for k in range(modulus)] * 2
        for start in range(modulus):
            count = 0
            for length in range(modulus+1):
                lower[length] = min(lower[length], count)
                upper[length] = max(upper[length], count)
                count += ok[start+length]
    return lower, upper


def sieve_bounds(last_prime, extra_wheel=None):
    primes = [p for p in range(11, last_prime+1, 2)
              if all(p % d for d in range(3, isqrt(p)+1, 2))]
    modulus = 35
    lo, hi = wheel_extrema(modulus)

    @lru_cache(None)
    def bounds(n, j):
        cycles, rem = divmod(n, modulus)
        if j == 0 or n == 0:
            return cycles*lo[-1]+lo[rem], cycles*hi[-1]+hi[rem]
        p = primes[j-1]
        previous_lo, previous_hi = bounds(n, j-1)
        k, r = divmod(n, p)
        small_lo, small_hi = bounds(k, j-1)
        big_lo, big_hi = bounds(k+1, j-1) if r else (small_lo, small_hi)
        # Exactly two residues are banned. Their two progression lengths are
        # k or k+1. Pulling earlier conditions back along either preserves them.
        counts = range(max(0, 2-(p-r)), min(2, r)+1)
        lost_hi = max((2-i)*small_hi+i*big_hi for i in counts)
        lost_lo = min((2-i)*small_lo+i*big_lo for i in counts)
        lower = max(0, previous_lo-lost_hi)
        upper = previous_hi-lost_lo
        if extra_wheel is not None and p == 13:
            w, mass, error = extra_wheel
            lower = max(lower, -((error-n*mass)//w))
            upper = min(upper, (n*mass+error)//w)
        return lower, upper

    return primes, bounds


def lower_counts(length, last_prime, extra_wheel=None):
    primes,bounds=sieve_bounds(last_prime,extra_wheel)
    return [(p,*bounds(length,i)) for i,p in enumerate(primes,1)]


def discrepancy():
    # An interval sum over a period has error at most the range of its
    # centred prefix sums. Reversal gives the same range for d and -d.
    w = 5*7*11*13
    mass = 3*5*9*11
    ok = bytes(gcd(k,w)==1 for k in range(w))*2
    error = 0
    for d in range(1,w//2+1):
        if gcd(d,w)!=1:
            continue
        total = low = high = 0
        for k in range(w):
            total += w*(ok[k]&ok[w+k-d])-mass
            if total<low:low=total
            if total>high:high=total
        assert total==0
        error = max(error, high-low)
    return w,mass,error


if __name__ == '__main__':
    from argparse import ArgumentParser
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--discrepancy',action='store_true')
    args=parser.parse_args()
    stats = (5005,1485,70510)
    if args.discrepancy:
        assert discrepancy() == stats
    rows = lower_counts(404017,197,stats)
    print('period, admissible classes, scaled discrepancy',stats)
    print('bounds for 404017 positions', [row for row in rows if row[0] in (89,149,197)])
    assert rows[-1][1] >= 188
