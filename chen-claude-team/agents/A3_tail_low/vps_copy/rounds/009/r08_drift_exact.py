"""Prove the last two translation costs using outward rational log intervals."""
from fractions import Fraction as F
from math import isqrt,ceil
from functools import lru_cache
from r08_move import N0, L

S=10**26
def atanh_log(x):
    a=(x-1)/(x+1);y=a*a;v=a
    v0=F(0)
    for j in range(41):
        v0+=v/(2*j+1);v*=y
    return 2*v0,2*v0+2*v/((2*41+1)*(1-y))
def outward(a,b):
    return F((a*S).__floor__(),S),F((b*S).__ceil__(),S)
TWO=outward(*atanh_log(F(2)))

@lru_cache(None)
def logs(x):
    x=F(x);k=x.numerator.bit_length()-x.denominator.bit_length()
    if x<2**k:k-=1
    assert k>=0 and 1<=x/(2**k)<2
    l,h=atanh_log(x/(2**k))
    return outward(k*TWO[0]+l,k*TWO[1]+h)

def costs(d,theta=False,parts=False):
    x=N0-2; c=F(11,10)
    ld,ud=logs(d);lx,ux=logs(x);l2d,u2d=logs(2*d);l2,u2=TWO
    l1,u1=logs(d+1)
    rt=F(isqrt(d*S*S),S)
    rl=logs((lx-c)/(u2d-c))[0]
    ru=logs((ux-c)/(l2d-c))[1]
    low=(F(d)*ld/(ud-c)-d*u2/(ld-1)+rt+4*d*l2/ud+
         F(d*x,(x-d))/(ux-c)+d*(rl+l2/(u2d-c)))/F(4284,100)
    high=(F(d)*ud/(ld-c)-d*l2/(ud-1)+rt+F(1,S)+4*d*u2/ld+
          F(d*x,(x-d))/(lx-c)+d*(ru+u2/(l2d-c)))/F(4284,100)
    if theta:
        # Abel's theta identity subtracts the integral of pi(t)/t.
        # On [10^6,D] Dusart gives pi(t)/t >= 1/(log D-1).
        low-=F(d-10**6)/(ld-1)/F(4284,100)
        high-=F(d-10**6)/(ud-1)/F(4284,100)
    if parts:
        assert ceil(low)==ceil(high) and ceil((d+1)/(u1-c))==ceil((d+1)/(l1-c))
        return ceil(high),ceil((d+1)/(l1-c))
    lo=max(low,(d+1)/(u1-c));hi=max(high,(d+1)/(l1-c))
    assert ceil(lo)==ceil(hi)
    return ceil(hi)

if __name__=='__main__':
    d=13517873196660
    for delta in [d,d+210,d+420]:print(delta,costs(delta),L-costs(delta))
    from r08_move import new_masks
    from pathlib import Path
    import json
    data=json.loads(Path(__file__).with_name('r08-move-log.json').read_text())
    d2=13693512568260
    for delta in [d2,d2+210]:print('theta',delta,costs(delta,True),L-costs(delta,True))
    assert [n for n,p in data['pairs']]==new_masks(N0+d2)
