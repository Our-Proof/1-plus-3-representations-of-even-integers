"""Classwise averages for actual prime shifts, independent of cutoff witnesses."""
from math import ceil, factorial, prod
from fractions import Fraction
from pathlib import Path
import json
import sys
basedir=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(basedir/'004'),str(basedir/'003')]
from r08_p2_fine import prime_list,SIEVE_LIMIT,dusart_upper,cycle_polynomial,DIGIT

A,B=4*10**18,401*10**16
W=3*5*7*11*13
Q=(3,5,7,11,13)
CUT=3000


def tail(primes,z,degree,heights,d=64):
    top=max(heights)
    ends=[-1]*len(heights)
    bins=[]
    old=dusart_upper(z,primes)
    u=v=1
    while z**degree*u<top*v:
        j=len(bins)
        for k,H in enumerate(heights):
            if z**degree*u<H*v: ends[k]=j
        u*=d+1;v*=d
        stop=min((z*u-1)//v,(top-1)//z**(degree-1))
        count=max(old,dusart_upper(stop,primes))
        bins.append(count-old);old=count
    if degree==5 and bins:
        from r08_p2_fine import encoded_power
        k=max(ends); modulus=DIGIT**(k+1)
        s=[0]+[encoded_power(bins,e,k) for e in range(1,6)]
        poly=(s[1]**5+10*s[1]**3*s[2]+15*s[1]*s[2]**2+20*s[1]**2*s[3]+20*s[2]*s[3]+30*s[1]*s[4]+24*s[5])%modulus
    elif bins:
        poly=cycle_polynomial(bins,degree,max(ends))
    else:
        return [0]*len(heights)
    assert factorial(degree)*(1+sum(bins))**degree<DIGIT-1
    out=[]
    for e in ends:
        if e<0:out.append(0);continue
        num=(poly%(DIGIT**(e+1)))%(DIGIT-1)
        assert num%factorial(degree)==0
        out.append(num//factorial(degree))
    return out


def mu(d):
    return (-1)**sum(d%p==0 for p in Q)


def class_data(lo,hi,d):
    h=hi-lo
    chosen=[q for q in Q if d%q==0]
    other=[q for q in Q if d%q]
    ph=prod(q-1 for q in chosen)
    density=Fraction(1,ph)*prod(Fraction(q-2,q-1) for q in other)
    cnt=0
    for e in range(1,W//d+1):
        if W//d%e==0:
            cnt+=mu(e)*(hi//(2*d*e)-lo//(2*d*e))
    forced=d if 3 in chosen else 3*d
    err=0
    for e in range(1,W//forced+1):
        if W//forced%e==0:
            k=forced*e
            err+=7_100_000_000+580_000_000*(k-1).bit_length()
    return cnt,Fraction(25,1071)*density,err


def main():
    ps=prime_list(SIEVE_LIMIT)
    heights=[B]
    ds=[3,4,5]
    totals=[tail(ps,CUT,k,heights)[0] for k in ds]
    population=sum(totals)
    print('gross tail',totals,population,flush=True)
    lower=json.loads((Path(__file__).parent/'r05_lower_masks.json').read_text())
    rows=[]
    total=0
    failures_at_slope=Fraction(0)
    intercept=Fraction(0)
    for key,raw in sorted(lower.items(),key=lambda item:int(item[0])):
        d=int(key);l=int(raw); size,coef,err=class_data(A,B,d)
        per_m=ceil((B-A)*coef)+err
        certified=max(0,size-population*per_m//l)
        rows.append((d,l,size,coef.numerator,coef.denominator,err,per_m,certified))
        total+=certified
        failures_at_slope+=population*coef/l
        intercept+=Fraction(population*(err+1),l)
    print('D lower size main_numerator main_denominator AP_error per_m successes')
    for row in rows: print(*row)
    print('successes',total,'fraction',total/((B-A)//2))
    # Universal subwindow after counting every even integer exactly once.
    slope=Fraction(1,2)-failures_at_slope
    print('affine: floor(slope*1e8), ceil(intercept)+1',int(slope*10**8),ceil(intercept)+1)
    # Two mod-3 classes reduce endpoint error in narrow blocks.
    l0,l3=int(lower['1']),int(lower['3'])
    c=Fraction(population)*(Fraction(1,l0)+Fraction(1,l3))
    slope3=Fraction(1,2)-c*Fraction(25,2142)
    b3=ceil(c*(7_100_000_000+580_000_000*2+1))+1
    print('two classes: floor(slope*1e8), intercept',int(slope3*10**8),b3)
    # With no AP at all, use the weaker of the two rough lower bounds, and
    # prime-power Fubini on all odd primes. Optionally ignore parity here.
    g=Fraction(population,min(l0,l3))
    print('one class: floor(slope*1e8), intercept',int((Fraction(1,2)-g*Fraction(25,1071))*10**8),ceil(g*(7_100_000_000+1))+1)


if __name__=='__main__': main()
