"""Exact uniform inverse-tail refund when restricting an old Rosser weight."""
from math import isqrt
from decimal import Decimal as D,getcontext
getcontext().prec=55
T=1500000;Q=1<<85
P=bytearray([1])*(T+1)
for p in range(2,isqrt(T)+1):
    if P[p]:P[p*p::p]=bytes((T-p*p)//p+1)
pairs=((500000,750000),(500000,1500000),(750000,1500000),(1000000,1500000))
acc={x:Q for x in pairs}
for p in range(500001,T+1,2):
    if not P[p]:continue
    for lo,hi in pairs:
        if lo<p<=hi:acc[lo,hi]=(acc[lo,hi]*(p-2)+p-2)//(p-1)
for lo,hi in pairs:print(lo,hi,D(acc[lo,hi])/Q,flush=True)
