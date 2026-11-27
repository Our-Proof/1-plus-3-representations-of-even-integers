"""Wheel majorant for the exterior conductor sum with a delayed continuous mass."""
from decimal import Decimal as D, getcontext
from functools import cache
from math import gcd, prod

getcontext().prec = 44
PRIMES = (2,3,5,7,11,13,17,19,23,29,31,37,41,43)
PAD = D('1e-28')

@cache
def shifted(limit, bound=131072):
    wheel = tuple(p for p in PRIMES if p<=limit)
    modulus = prod(wheel)
    rho = D(prod(p-1 for p in wheel))/modulus
    scale = 1 << 55
    harm = 0
    peak = D(0)
    for m in range(1,bound+1):
        if gcd(m,modulus)!=1:continue
        harm += (scale+m-1)//m
        if m==1:continue
        k = m.bit_length()-1
        z = D(m-2**k)/(m+2**k)
        # These three positive atanh terms give an elementary lower bound for log m.
        lo = D('.6931471805599453')*k+2*z*(1+z*z/3+z**4/5)
        peak=max(peak,D(harm)/scale-rho*lo)
    end_bound=D(harm)/scale-rho*D(bound).ln()+D(3*2**len(wheel))/bound
    slack=(1-max(end_bound,peak)-PAD)/rho
    assert slack>0
    return wheel, rho, slack

@cache
def bumps(limit):
    primes=[p for p in range(limit+1,1001) if all(p%k for k in range(2,1+int(p**.5)))]
    out=D('.003').exp()
    for p in primes:out*=1+D(3)/(p*(p-1))
    return out+PAD

@cache
def divisors(limit):
    wheel,rho,delay=shifted(limit)
    ds=[(D(0),D(1))]
    for p in wheel[1:]:
        ds += [(l+D(p).ln()-PAD,c*3/(p-1)+PAD) for l,c in ds]
    return ds

def outer(limit,v):
    wheel,rho,h=shifted(limit)
    cost=D(0)
    for l,c in divisors(limit):
        if l>v:continue
        t=v-l
        terms=[max(0,t-i*h)*rho for i in (1,2,3)]
        cost+=c*(1+3*terms[0]+D('1.5')*terms[1]**2+terms[2]**3/6)
    return cost*bumps(limit)+PAD

if __name__=='__main__':
    from sys import argv
    for s in map(int, argv[1:] or [13,19,23,29,31,37]):
        print(s,'delay',round(shifted(s)[2],7),'outer',*(round(outer(s,D(v)),6) for v in (35,50,70,100)),flush=True)

def ratio_above(limit, v, delay):
    """Four Taylor-coefficient ratios on [v,infinity) after every shift is active."""
    from math import comb, factorial
    wheel=tuple(p for p in PRIMES if p<=limit)
    rho=D(prod(p-1 for p in wheel))/prod(wheel)
    ds=[(D(0),D(1))]
    for p in wheel[1:]:
        ds += [(l+D(p).ln()-PAD,c*3/(p-1)+PAD) for l,c in ds]
    assert all(l+3*delay+2*PAD<v for l,c in ds)
    old=[D('2.05')*c for c in (1,D('1.5'),D(3)/8,D(1)/48)]
    bounds=[]
    for j in range(4):
        numerator=sum(c*sum(D(comb(3,i))*rho**i/D(factorial(i))*comb(i,j)
                              *(v-l-i*delay)**(i-j) for i in range(j,4)) for l,c in ds)
        denominator=sum(old[i]*comb(i,j)*v**(i-j) for i in range(j,4))
        bounds.append(bumps(limit)*numerator/denominator+PAD)
    return bounds
