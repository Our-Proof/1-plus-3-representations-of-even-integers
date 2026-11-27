"""Universal finite-support obstruction from mixed differences on prime subsets."""
from decimal import Decimal as D,getcontext,ROUND_CEILING
from math import isqrt,factorial
getcontext().prec=50
T=1500000; S=10**15
s=bytearray([1])*(T+1)
for p in range(2,isqrt(T)+1):
    if s[p]:s[p*p::p]=bytes((T-p*p)//p+1)
levels=(20,30,40,50,60,70,80)
edges={(l,k):int((D(l)/k).exp().to_integral_value(rounding=ROUND_CEILING))+1
       for l in levels for k in range(2,15)}
thresholds=sorted({x for x in edges.values() if x<T},reverse=True)
values={}
total=0;count=0;p=T
for w in thresholds:
    while p>w:
        if s[p]:
            total+=S//(p-2)
            count+=1
        p-=1
    values[w]=(D(total)/S,D(total+count)/S)
for l in levels:
    best=[(D(0),0),(D(0),0)]
    for k in range(2,15):
        w=edges[l,k]
        if w>=T:continue
        low,high=values[w]; max_t=1/D(w-1)
        e=D(1)
        for j in range(k):e*=max(D(0),low-j*max_t)
        e/=factorial(k)
        for parity in (0,1):
            denom=max(high**(k-j)/factorial(k-j) for j in range(parity,k+1,2))
            bound=e/denom-D('1e-30')
            if bound>best[parity][0]:best[parity]=(bound,k)
    print(l,'lower',*best[0],'upper',*best[1],flush=True)
