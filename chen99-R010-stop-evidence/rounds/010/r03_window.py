"""Rational short-window verification using the theta estimate after (4.9)."""
from fractions import Fraction as Q
from math import factorial

def logs(x):
    n=0
    while x>=2:
        x/=2
        n+=1
    def core(y):
        z=(y-1)/(y+1)
        ls=2*sum(z**(2*j+1)/(2*j+1) for j in range(40))
        return ls,ls+2*z**81/(81*(1-z*z))
    a,b=core(Q(2))
    c,d=core(x)
    return n*a+c,n*b+d

b=Q(456,1000)
a=Q(1,10**13)
T=1-4*b/3+b*b/2
D=Q(1,6)-b*b/3+b**3/6-2*a**3/(3*b)-8*(1-b)*Q('0.00000005331')
eta=Q('.006314')
pi_lower=Q(3141592653,10**9)
atan=lambda x,n:sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n))
assert 16*atan(Q(1,5),12)-4*atan(Q(1,239),3)>pi_lower
h=Q('1120447.5')
G=350-logs(h/Q('2.0001'))[0]
Delt=Q(1,10**13)
ms=(1+eta)*Q('2.2258')*G*G+Q('31.612')*(1+eta)**2/(eta*pi_lower)+(1+1/eta)**2*Delt/2
assert T*ms/D<Q('1120447.08')<h
assert h/Q(10**20)<Delt
assert 210<h and Q('11.208')*(logs(Q(2))[0])**2>4
print('threshold < 1120447.08; h=',h,'; adjacent even integers=',h//2)
