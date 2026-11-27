"""Elementary lower constant for U_N, with tiny finite Euler-product certificate."""
from decimal import Decimal as D,getcontext
from math import isqrt
getcontext().prec=55
B=100000;Q=10**40
flags=bytearray([1])*(B+1)
for p in range(2,isqrt(B)+1):
    if flags[p]:flags[p*p::p]=bytes((B-p*p)//p+1)
v=Q
for p in range(3,B+1,2):
    if flags[p]:v=v*((p-1)**2-1)//((p-1)**2)
# For every integer k>=n, integrate (1/t-1/(k+1)) over [k,k+1],
# obtaining at least 1/(2(k+1)^2). Sum the integral lower bound to infinity.
G=sum(D(1)/i for i in range(1,1001))-D(1000).ln()-1/D(2002)+D('1e-30')
# Remaining Euler factors have loss at most sum_{m>=B} 1/m^2 <=1/(B-1).
C2=D(v)/Q*(1-1/D(B-1))-D('1e-30')
U=2*(-G).exp()*C2-D('1e-30')
assert U>D('.74130')
print('C2>',C2,'gamma<',G,'U_N>',U)
