"""Bound three-factor prime shifts by sieving P=N-abc on the smallest factor."""
from bisect import bisect_right
from math import gcd
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / '004'))
from r08_p2_fine import SIEVE_LIMIT, prime_list, dusart_upper


def cuberoot(x):
    hi = 1 << ((x.bit_length() + 2) // 3)
    lo = 0
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**3 <= x:
            lo = mid
        else:
            hi = mid
    return hi if hi**3 <= x else lo


def factor_pairs(H, z, primes, base=256):
    max_a = cuberoot(H-1)
    assert max_a < SIEVE_LIMIT
    n = d = 1
    upper = []
    budget = []
    mass = []
    total = bisect_right(primes, z)
    while z**3*n < H*d:
        budget.append(min(max_a, (H*d-1)//(z*z*n)))
        n *= base+1
        d *= base
        end = min((z*n-1)//d, (H-1)//(z*z))
        upper.append(min(max_a, end))
        new_total = max(total, dusart_upper(end,primes))
        mass.append(new_total-total)
        total = new_total
    # Every pair in bins i,j permits a <= min(upper[i],budget[i+j]).
    table = {}
    for i,m in enumerate(mass):
        if 2*i >= len(mass):
            break
        for j in range(i,len(mass)-i):
            boundary = min(upper[i],budget[i+j])
            pairs = m*(mass[j]+1)//2 if i==j else m*mass[j]
            table[boundary] = table.get(boundary,0)+pairs
    return table


def conditioned(primes, table, z, W):
    units = [r for r in range(W) if gcd(r,W)==1]
    allowed = [[r for r in units if gcd(r-t,W)==1] for t in units]
    freq = [0]*W
    idx = bisect_right(primes,z)
    triples = 0
    for boundary, pairs in sorted(table.items()):
        while idx < len(primes) and primes[idx] <= boundary:
            freq[primes[idx]%W] += 1
            idx += 1
        triples += pairs*max(sum(freq[r] for r in residues) for residues in allowed)
    return triples


if __name__ == '__main__':
    primes=prime_list(SIEVE_LIMIT)
    for H,z in [(399*10**16,50000),(3*10**18,3000)]:
        table=factor_pairs(H,z,primes)
        for W in (1,3,5,7,15,21,35,105):
            print(H,z,W,conditioned(primes,table,z,W),flush=True)
