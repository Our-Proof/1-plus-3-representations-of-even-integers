"""Independent trial-division mask, two-anchor boundary check, and prime at the cap."""
from math import gcd, isqrt, prod

slots = 862


def omega(n):
    for d in range(3, isqrt(n)+1, 2):
        if n % d == 0:
            return 1+omega(n//d)
    return 1


good = [omega(3 + 2*i) <= 2 for i in range(6*slots)]
assert sum(good) == 3286 and sum(good[:slots]) == 615


def worst_deficit(first):
    highest = 0
    witness = None
    for gap in range(1, slots+1):
        prefix = minimum = 0
        start = first
        for j in range(first, slots):
            prefix += 4-5*(good[j] or good[j+gap])
            if prefix-minimum > highest:
                highest = prefix-minimum
                witness = gap, start, j
            if prefix < minimum:
                minimum, start = prefix, j+1
    return highest, witness


assert worst_deficit(0) == (135, (630, 72, 861))
assert worst_deficit(135) == (134, (630, 171, 861))

p = 10**20-11
prime_factors = [2, 2, 11, 179, 80329, 158059983397]
assert prod(prime_factors) == p-1
for q in set(prime_factors):
    assert all(q % d for d in range(2, isqrt(q)+1))
    assert gcd(pow(2, (p-1)//q, p)-1, p) == 1
assert pow(2, p-1, p) == 1
print('allowed counts 3286 and 615; two-anchor deficits 135 and 134; cap prime',p)
