"""Independent root-node square-weight audit for the 31# class."""
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "003"))
import r05_buchstab as sieve

J = 95_650_000_000_000_000
B = 401 * 10**16
Z = 40_000


def endpoint(m, f, lower):
    bits = (m-1).bit_length()
    e = 4_010_000_000 + 336_840_000 * bits
    if lower:
        return max(0, J // f - e)
    upper = min((J+f-1)//f+e, B//m+1)
    v = 420 - 7*bits
    return min(upper, (20*B)//(f*v)+1) if v>0 else upper


def check():
    ps = [p for p in range(37, Z+1, 2) if all(p%t for t in range(3, isqrt(p)+1, 2))]
    sieve.PRIMES = ps
    sieve.intersection_bound = endpoint
    base = endpoint(1,1,True) - Z
    gain = 0
    for j, r in enumerate(ps):
        rec = sieve.sifted_bound(r, r-1, j, False)
        base -= rec
        original = endpoint(r, r-1, False)
        squares = original
        singles = 0
        interactions = 0
        for i,p in enumerate(ps[:min(24,j)]):
            v = (r-1)*(p-1)
            low = endpoint(r*p, v, True)
            if not low: break
            singles += low
            interactions += 2*sum(endpoint(r*p*t, v*(t-1), False) for t in ps[:i])
            squares = min(squares,original - singles**2//(singles+interactions))
        gain += max(0,rec-squares)
    upper = 13_085_122_238_014_297 + 21_416_854_202
    print("raw Buchstab, gain, rough, P2", base, gain, base+gain, base+gain-upper)


if __name__ == "__main__":
    check()
