"""Bounds for the rough count with X>=exp(500) and T>=10^6."""
from fractions import Fraction
from math import factorial,isqrt

limit=10**6
flags=bytearray([1])*(limit+1)
flags[:2]=b'\0\0'
for p in range(2,isqrt(limit)+1):
    if flags[p]: flags[p*p::p]=bytes(1+(limit-p*p)//p)
scale=1<<64
V=scale; S=0
for p in range(2,limit+1):
    if flags[p]:
        V=(V*(p-1)+p-1)//p
        S+=(scale+p-1)//p
print('primes, product upper numerator, reciprocal upper numerator, scale:',sum(flags),V,S,scale)
assert 100_000*V<4099*scale and S<4*scale
assert Fraction(4**33,factorial(33)) < Fraction(1,10**15)
assert 33*(limit+1)**32 < 2**650
