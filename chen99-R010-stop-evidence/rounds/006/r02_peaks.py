"""Pigeonhole actual T3 peaks in each of the 32 classes, H=3e18, z=3000."""
from fractions import Fraction
from itertools import combinations
from math import prod

Q = (3,5,7,11,13)
A, B = 4*10**18, 401*10**16
triples = 27_430_891_214_011_109


def subsets(qs):
    for k in range(len(qs)+1):
        yield from combinations(qs,k)


def triple_peak(chosen):
    D = prod(chosen)
    other = [q for q in Q if q not in chosen]
    coef = Fraction(1,prod(q-1 for q in chosen)) * prod(Fraction(q-2,q-1) for q in other)
    raw = (B-A)*coef//43
    # With 3 absent, the condition p+m != 0 mod 3 specifies one unit class: p=m mod 3.
    base=D if 3 in chosen else 3*D
    for subset in subsets([q for q in other if q!=3]):
        d=base*prod(subset)
        raw -= 8_020_000_000 + 673_680_000 * (d-1).bit_length()
    size = 0
    for subset in subsets(other):
        d = D*prod(subset)
        size += (-1)**len(subset) * (B//(2*d)-A//(2*d))
    peak = -(-(triples*raw)//size)
    return D, size, raw, peak


if __name__=='__main__':
    results=sorted(triple_peak(chosen) for chosen in subsets(Q))
    assert all(size>0 and raw>0 for D,size,raw,peak in results)
    assert sum(size for D,size,raw,peak in results)==(B-A)//2
    for row in results: print(*row)
