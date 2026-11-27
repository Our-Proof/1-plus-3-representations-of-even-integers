"""Upper bounds for the Selberg numerator relative error at small radii."""
from decimal import Decimal as D, getcontext
from math import isqrt, prod

getcontext().prec=48
primes=[p for p in range(3,4001,2)
        if all(p%i for i in range(3,isqrt(p)+1,2))]
values=[]
for p in primes:
    x=D(p)**(D(1)/3)
    lo,hi=x-D("1e-40"),x+D("1e-40")
    assert lo**3<p<hi**3
    den=1+(2*lo+lo**2)/(p*(p-2))
    values.append(D(p-1)/(p-2)*(1+1/lo**2)/den+D('1e-40'))
values.sort(reverse=True)
# For any prime past the tabulation, discard the denominator and use p>=4000.
tail=(1+D(1)/3998)*(1+D(1)/D(250))
assert D(4000)**2>250**3
for low,high in ((350,400),(400,450),(450,500),(500,550),(550,600),(600,750),(750,1000)):
    n=0
    pprod=1
    while D(pprod*primes[n]).ln()<high+D('1e-36'):
        pprod*=primes[n]
        n+=1
    assert tail<values[n-1]
    moment=prod(values[:n])
    relerr=17*moment/D('.757')*(-D('.08')*low/3).exp()+D('1e-32')
    print(low,high,n,'max excess',format(relerr,'.10g'))
