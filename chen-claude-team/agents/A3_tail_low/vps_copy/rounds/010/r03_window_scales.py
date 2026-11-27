"""Exact finite bands for the adjustable published mean-square inequality."""
from fractions import Fraction as Q

def ln_bounds(x):
    n=0
    while x>=2:
        x/=2
        n+=1
    def c(y):
        t=(y-1)/(y+1)
        lower=2*sum(t**(2*i+1)/(2*i+1) for i in range(32))
        return lower,lower+2*t**65/(65*(1-t*t))
    l,h=c(x); a,b=c(Q(2))
    return l+n*a,h+n*b

def atan(x,k):
    return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(k))
pi_lo=16*atan(Q(1,5),16)-4*atan(Q(1,239),5)
pi_hi=16*atan(Q(1,5),17)-4*atan(Q(1,239),4)
a=Q(1,10**13)
b=Q(4563109873,10**10)
T=1-4*b/3+b*b/2
D=Q(1,6)-b*b/3+b**3/6-2*a**3/(3*b)-8*(1-b)*Q(1,10**35)
# x >= e^200, sqrt(2) log^2(2x)/(8pi sqrt(x)) < 1e-35;
# series below lower bound e^100.
from math import factorial
assert sum(Q(100)**j/factorial(j) for j in range(170))>10**42
assert Q(2)*201**2/(24*10**42)<Q(1,10**35)
V0=Q('2.2258'); Q0=Q('31.612')
# Cubic cuts the global minimum of T/D0; maximum b allowed here gives a lower
# bound for the minimum ratio 2/b*. This covers every 0<b<=1/2.
rmax=Q(456310988,10**9)
assert 2-6*rmax+4*rmax**2-rmax**3<0

for s,h,eta,bound in [(320,Q('931969.9'),Q('.0069268'),Q('931969.85')),
                       (300,Q('816013.5'),Q('.0074061'),Q('816013.14'))]:
    L=s-ln_bounds(h/Q('2.0001'))[0]
    delta=Q(1,10**70)
    assert h/Q(10**84)<delta   # e^200>10^84
    m=V0*(1+eta)*L**2+Q0*(1+eta)**2/(pi_lo*eta)+(1+1/eta)**2*delta/2
    assert T*m/D<bound<h
    slots=h//2
    prev=Q(2*slots)
    Lprev=s-ln_bounds(prev/Q('2.0001'))[1]
    q=Q0/pi_hi
    # Min_eta [A(1+eta)+q(1+eta)^2/eta] = A+2q+2sqrt(q(A+q)).
    A=V0*Lprev**2; ideal_ratio=2/rmax
    target=(prev/ideal_ratio-A-2*q)/2
    assert target<=0 or target**2<q*(A+q)
    print(s,'h',h,'upper threshold',bound,'adjacent evens',slots,'previous ceiling',prev)
assert Q('11.208')*200**2<816000
