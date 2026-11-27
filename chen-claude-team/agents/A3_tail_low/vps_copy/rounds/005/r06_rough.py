"""Integer certificate for the elementary rough count used at log N = 21000."""
from math import factorial, isqrt
from fractions import Fraction

limit = 2_000_000
flags = bytearray([1]) * (limit + 1)
flags[:2] = b'\0\0'
for p in range(2, isqrt(limit) + 1):
    if flags[p]:
        flags[p*p::p] = bytes(1 + (limit - p*p)//p)
scale = 1 << 75
upper = scale
for p in range(2, limit+1):
    if flags[p]:
        upper = (upper*(p-1)+p-1)//p
assert upper*1000 < 39*scale
assert Fraction(16**101, factorial(101)) < Fraction(1, 10**25)
assert 101*(limit+1)**100 < 2**2200
print(sum(flags), upper, scale)
