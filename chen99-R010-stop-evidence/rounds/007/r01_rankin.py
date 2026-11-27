"""Certify the number of possible medium divisors for the adaptive finite sieve."""
from math import isqrt
from decimal import Decimal as D
T=1_500_000
P=1<<50
Q=1<<16
s=bytearray([1])*(T+1)
for p in range(2,isqrt(T)+1):
    if s[p]: s[p*p::p]=bytes((T-p*p)//p+1)
moment=0
for p in range(3,T+1,2):
    if s[p]:
        num=isqrt(isqrt(p*Q**4))+1
        moment+=(num*P+p*Q-1)//(p*Q)
assert moment==16305865628040198 and D(moment)/P<D('14.483')
print('sum(p^(-3/4)) <',moment,'/',P)
for m in (1000,10000,22027,50000,100000,500000,1000000):
    scale=10**12
    v=sum(scale//(p-2) for p in range(m+1,T+1) if s[p])-(scale+m-2)//(m-1)
    print('integer upper-sieve error lower bound if sqrt(H)<=',m,':',v,'/',scale)
