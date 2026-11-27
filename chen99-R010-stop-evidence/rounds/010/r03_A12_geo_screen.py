"""Heuristic geometry ranking only; proof uses exact script separately."""
from math import log,sqrt
from r03_directional import small_primes,H
from r03_A12_tail_kernel import kcap,PH
from bisect import bisect_right
P=small_primes(500000)
rows=[]
for A in (10000,15000,20000,25000,30000,35000,40000,50000):
    na=bisect_right(P,A)-bisect_right(P,5000)
    amin=P[bisect_right(P,5000)];amax=P[bisect_right(P,A)-1]
    for B in (150000,200000,250000,300000,350000,400000,500000):
        nb=bisect_right(P,B)-bisect_right(P,100000)
        bmin=P[bisect_right(P,100000)];bmax=P[bisect_right(P,B)-1]
        X=(H-5001)//(A*B);nc=X/log(X)*(1+1/log(X)+2/log(X)**2+6/log(X)**3)-B/log(B)
        M=na*nb*nc*33/128
        LA=amax*bmax-amin*bmin;LC=X-B-1
        h=18000000
        phi=h*0.9994
        a=na*nb*kcap(LA//h+1)-1485*(na*nb)**2/phi
        c=nc*kcap(LC//h+1)-1485*nc**2/phi
        cost=16446*sqrt(a*c)/PH
        budget=M*307712991850137/10002964480772881
        rows.append((cost/budget,A,B,int(M),int(cost),int(X),na,nb))
for row in sorted(rows)[:15]:print(row)
