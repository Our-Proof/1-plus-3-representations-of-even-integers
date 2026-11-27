"""One-dimensional prime-gap bounds at two scales, with exact endpoints."""
from math import gcd, isqrt
from pathlib import Path
import runpy

certify = runpy.run_path(str(Path(__file__).resolve().parents[1] / '008/r09_pgs_edges.py'))['certify']
H = 4 * 10**18
X = 10**20


def certified_multiplier(cap, input_gap, output_gap):
    # A previous large prime P assures d < 3 + k*input_gap.
    # Reserve output_gap places at the right edge of the residual table.
    high = (cap - output_gap - 3) // input_gap
    from subprocess import check_output
    for k in range(high | 1, 2, -2):
        if k > high:
            continue
        proposed = check_output(['factor', str(k)], text=True).split()[1:]
        if proposed == [str(k)]:
            certify(k)
            return k
    raise ValueError('no suitable odd prime')


def sieve(top):
    table = bytearray([1]) * (top+1)
    table[:2] = bytes(2)
    for p in range(2, isqrt(top)+1):
        if table[p]:
            table[p*p::p] = bytes((top-p*p)//p + 1)
    return table


def short_case():
    primes = sieve(8000)
    # N=6u+2r. The 862 candidate odd P=2u-1-2j must contain a prime.
    for r, first, expected in ((0,222,14),(1,222,13),(2,0,14)):
        steps = []
        for j in range(first, first+862):
            d = 2*r+3+6*j
            steps.append(next(s for s in range(30) if primes[d+2*s]))
        assert max(steps) == expected
        print('small factor 3:', r, first, max(steps))


def density_guard():
    primes = sieve(2257)
    total = 0
    for n in range(1,1129):
        total += primes[2*n+1]
        assert 24*total >= n


if __name__ == '__main__':
    short_case()
    density_guard()
    for prime_cap, prime_gap, residual_cap, residual_gap in (
        (H,1476,H,1476), (X,1724,127976334671,464), (X,1724,X,1724)
    ):
        k = certified_multiplier(residual_cap, prime_gap, residual_gap)
        assert 3 + k*prime_gap + residual_gap <= residual_cap
        assert (H-3)//k >= 4
        print('prime multiplier, target endpoint, even slots:', k, k*prime_cap, residual_gap//2)
