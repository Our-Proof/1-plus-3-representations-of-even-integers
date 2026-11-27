"""Verify the failed uniform product bound at the published BJS parameters."""
from fractions import Fraction
from math import isqrt

u = 1_000_726_541
v = 1_001_700_097
small = bytearray([1]) * (isqrt(v) + 1)
small[:2] = bytes(2)
interval = bytearray([1]) * (v - u + 1)
for p in range(2, len(small)):
    if small[p]:
        small[p*p::p] = bytes(len(small[p*p::p]))
        start = (-u) % p
        interval[start::p] = bytes(len(interval[start::p]))

assert interval[0] and interval[-1]
prime_count = sum(interval[:-1])
assert prime_count == 47_184

# Positive atanh series bounds log 10 below, hence also log u > 9 log 10.
w = Fraction(9, 11)
lower_log_ten = 2 * sum(w**k / k for k in range(1, 80, 2))
assert 9 * lower_log_ten > Fraction(2072, 100)
excess = Fraction(prime_count, v) - Fraction(100 * (v - u), 2072 * u)
assert excess == Fraction(39_395_562_194_246, 259_628_819_156_255_189_543)
assert excess > Fraction(1452, 10**10)
print(f"{prime_count} primes in [{u}, {v}), logarithmic excess > {excess}")
