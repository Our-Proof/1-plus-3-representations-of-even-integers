"""Local upper bounds on starts of two failures. No large primes are enumerated."""
from functools import cache
from itertools import combinations
from math import gcd, isqrt

GAP = 1724
SLOTS = GAP // 2


def good_table(limit):
    primes = bytearray([1]) * (limit+1)
    primes[:2] = bytes(2)
    for p in range(2,isqrt(limit)+1):
        if primes[p]:
            primes[p*p::p] = bytes((limit-p*p)//p+1)
    good = primes.copy()
    for p in range(3,isqrt(limit)+1,2):
        if primes[p]:
            for q in range(p,limit//p+1,2):
                if primes[q]:
                    good[p*q] = 1
    return good


def certify_pair_start_bounds():
    anchors = 5
    good = good_table(anchors*GAP+3)
    b = sum(1<<i for i in range(anchors*SLOTS)
            if not good[2*i+1] and not good[2*i+3])
    shifts = [b>>s for s in range((anchors-1)*SLOTS+1)]
    mask = (1<<SLOTS)-1
    calls = [0]*anchors

    def bounds(bits):
        count, min_prefix, high, prefix_high = 0,0,0,0
        while bits:
            low_bit = bits & -bits
            j = low_bit.bit_length()-1
            min_prefix = min(min_prefix,137*count-2*j)
            count += 1
            value = 137*count-2*(j+1)
            high = max(high,value-min_prefix)
            prefix_high = max(prefix_high,value)
            bits ^= low_bit
        return prefix_high,high

    def visit(v, distance, depth):
        calls[depth] += 1
        prefix, interior = bounds(v)
        if prefix <= 0 and interior <= 404:
            return
        if depth == anchors-1:
            raise ValueError((distance,prefix,interior))
        for h in range(1,SLOTS+1):
            visit(v & shifts[distance+h],distance+h,depth+1)

    visit(b & mask,0,0)
    print("pair-start certificate, nodes by depth",calls)


def certify_210():
    window = 30001
    span = 363
    good = good_table(window+210*(span-1))
    n = (window-3)//2+1
    # At offset 3+2i failing at a multiple of 210 requires a unit modulo 210.
    all_bad = sum(1<<i for i in range(n+105*(span-1))
                  if gcd(3+2*i,210)==1 and not good[3+2*i])
    mask = (1<<n)-1
    base = all_bad & mask
    shifts = [all_bad>>(105*k) for k in range(span)]

    def excludes(b):
        # 862 successive zero bits. Build runs with binary doubling.
        u = mask & ~b
        run = u
        length = 1
        for digit in bin(SLOTS)[3:]:
            run &= run>>length
            length *= 2
            if digit=='1':
                run &= u>>length
                length += 1
        assert length == SLOTS
        return bool(run)

    pairs = {s for s in range(1,span) if not excludes(base & shifts[s])}
    assert len(pairs)==32
    count=0
    for i,j,k in combinations(sorted(pairs),3):
        if j-i in pairs and k-i in pairs and k-j in pairs:
            assert excludes(base & shifts[i] & shifts[j] & shifts[k])
            count+=1
    assert count==251
    print("multiples of 210, remaining pair distances and quadruples",len(pairs),count)


if __name__=='__main__':
    certify_pair_start_bounds()
    certify_210()
