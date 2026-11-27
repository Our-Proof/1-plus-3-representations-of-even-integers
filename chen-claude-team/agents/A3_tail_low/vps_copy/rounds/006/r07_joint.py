"""Independent global Bonferroni replay for the 17# family and missing primes."""
from bisect import bisect_right
from itertools import combinations
from math import gcd, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "005"))
from r02_conditioned import factor_pairs, prime_list, SIEVE_LIMIT

A, B, Z = 4*10**18, 401*10**16, 40_000
PQ = prime_list(SIEVE_LIMIT)
EDGES = sorted(factor_pairs(B, Z, PQ).items())


def extreme(d, take_min):
    frequencies = [0]*d
    # A prime a>Z never occupies a non-unit residue for the moduli here.
    units = sum(gcd(t, d) == 1 for t in range(d))
    at_min = units
    extremum = total = 0
    i = bisect_right(PQ, Z)
    for upper, pairs in EDGES:
        while PQ[i] <= upper:
            residue = PQ[i] % d
            i += 1
            previous = frequencies[residue]
            frequencies[residue] += 1
            if take_min and previous == extremum:
                at_min -= 1
                if at_min == 0:
                    extremum += 1
                    at_min = frequencies.count(extremum)
            if not take_min and previous == extremum:
                extremum += 1
        total += pairs * extremum
    return total


def complement_extreme(base, d, take_min):
    # t indexes a unit modulo d. f is the one excluded unit modulo base.
    # Increment each allowed (t,f) exactly once for every prime.
    freq = [0]*(base*d)
    at_min = (base-1)*sum(gcd(t,d) == 1 for t in range(d))
    extreme_value = total = 0
    i = bisect_right(PQ,Z)
    possible = {r: tuple(f for f in range(1,base) if f != r)
                for r in range(1,base)}
    for upper, pairs in EDGES:
        while PQ[i] <= upper:
            a = PQ[i]
            i += 1
            start = base*(a % d)
            for f in possible[a % base]:
                index = start+f
                previous = freq[index]
                freq[index] += 1
                if previous != extreme_value:
                    continue
                if take_min:
                    at_min -= 1
                    if at_min == 0:
                        extreme_value += 1
                        at_min = freq.count(extreme_value)
                else:
                    extreme_value += 1
        total += pairs*extreme_value
    return total


def sweep(last_divisor, missing, selected=89):
    modulus = prod(p for p in PQ if p <= last_divisor and p != abs(missing))
    aux = [p for p in PQ if last_divisor < p <= selected]
    def contribution(d, take_min):
        if missing < 0:
            return complement_extreme(-missing,d,take_min)
        return extreme(missing*d,take_min)

    whole = contribution(1,False)
    singles = {p: contribution(p,True) for p in aux}
    overlaps = {(p,q): contribution(p*q,False) for p,q in combinations(aux,2)}
    masks = 0
    maxima = {}
    for bits in range(1 << len(aux)):
        fixed = tuple(q for j,q in enumerate(aux) if bits >> j & 1)
        product = modulus * prod(fixed)
        if B//product == (A-1)//product:
            continue
        masks += 1
        active = []
        result = running = whole
        for p in aux:
            if p in fixed:
                continue
            running += sum(overlaps[q,p] for q in active) - singles[p]
            result = min(result, running)
            active.append(p)
        group = fixed[0] if fixed else 0
        maxima[group] = max(maxima.get(group, (0,())), (result,fixed))
    print("base", modulus, "missing", missing, "candidate masks", masks, flush=True)
    print("targets", B//modulus-(A-1)//modulus, "raw triple", whole, flush=True)
    for k,row in sorted(maxima.items()):
        print("least extra, upper, mask", k, *row, flush=True)
    return maxima


if __name__ == "__main__":
    threshold = int(sys.argv[1]) if len(sys.argv)>1 else 17
    missing = int(sys.argv[2]) if len(sys.argv)>2 else 1
    sweep(threshold, missing)
