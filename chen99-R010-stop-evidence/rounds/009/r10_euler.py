"""Integer upper bounds for adjustable Euler moments of the Selberg numerator."""
from fractions import Fraction as F
from functools import cache
from math import isqrt
from decimal import Decimal as D, getcontext
getcontext().prec=46
SCALE=1<<60
LIMIT=8192
primes=[p for p in range(3,LIMIT+1,2) if all(p%q for q in range(3,isqrt(p)+1,2))]

def up(v):
    return -(-v.numerator*SCALE//v.denominator)

@cache
def inv_power(n,a,b):
    # Float is only an initial guess. Both final inequalities are exact.
    target=SCALE**b; factor=n**a; v=int(SCALE*n**(-a/b))
    while v**b*factor>target: v-=1
    while (v+1)**b*factor<=target: v+=1
    return F(v,SCALE),F(v+1,SCALE)

@cache
def model(a,b):
    sigma=F(a,b)
    assert F(1,2)<sigma<1
    def bounds(n):return inv_power(n,a,b)
    lo,hi=bounds(2)
    zeta=sum(bounds(n)[1]**2 for n in range(1,401))+400*bounds(400)[1]**2/(2*sigma-1)
    mass=up((1+hi)*(1-lo**2)*zeta)
    ratios=[]
    for p in primes:
        lo,hi=bounds(p)
        elo=1+(2*lo+p*lo**2)/(p-2)
        ehi=1+(2*hi+p*hi**2)/(p-2)
        mass=up(F(mass,SCALE)*ehi*(1-lo**2))
        ratios.append(up(max(1,F(p-1,p-2)*(1+hi)/elo)))
    tail=2*F(LIMIT,LIMIT-2)*(bounds(LIMIT)[1]/sigma+bounds(LIMIT)[1]**2/(2*sigma))
    assert tail<F(1,10)
    mass=up(F(mass,SCALE)/(1-tail)/F(757,1000))
    ratios.sort(reverse=True)
    omitted=up((1+F(1,LIMIT-2))*(1+bounds(LIMIT)[1]))
    return mass,ratios,omitted

@cache
def moment(a,b,limit_log,extra=143):
    mass,ratios,omitted=model(a,b)
    # e < 2.71828182846 (e.g. sum 1/k! up to 20 with its geometric tail).
    cap=extra*271828182846**limit_log; unit=10**(11*limit_log)
    primorial=1; count=0
    for p in primes:
        if primorial*p*unit>cap:break
        primorial*=p;count+=1
    assert omitted<ratios[count-1]
    for v in ratios[:count]:
        mass=(mass*v+SCALE-1)//SCALE
    return mass,count

if __name__=='__main__':
    for limit in (350,375,400,425,450,475,500):
        line=[]
        for a,b in ((9,16),(7,12),(3,5)):
            upper,count=moment(a,b,limit)
            c=(upper+SCALE-1)//SCALE
            err=D(c)*(-(1-D(a)/b)*D('.08')*limit).exp()
            line.append((f'{a}/{b}',c,f'{err:.8g}'))
        print(limit,count,line)
