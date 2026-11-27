"""Exact finite checks for the dyadic density bridge in the lead report."""
from math import isqrt
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'009'))
from lead_global_window import log_bounds

k=1800000011
upper_prime=142*10**18-137
last_residual=1854*k+1
assert all(k%d for d in range(2,isqrt(k)+1))
assert log_bounds(F(last_residual))[1]<F('28.84')
assert log_bounds(F(k*upper_prime,2))[0]>67
limit=20001
sieve=bytearray([1])*(limit+1)
sieve[:2]=bytes(2)
for p in range(2,isqrt(limit)+1):
    if sieve[p]:
        sieve[p*p::p]=bytes((limit-p*p)//p+1)
count=0
for n in range(1,10001):
    count+=sieve[2*n+1]
    assert 279*count>=20*n
assert F(20001,1)/F('27.84')-1>=F(200000,279)
assert F(2)/F('27.84')>F(20,279)
cut=k*1854//2
assert 280*cut<10**18-1
print('prime multiplier, maximum cell width, last even:',k,cut,k*upper_prime+3)
