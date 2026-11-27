"""Low-degree hit-count upper sieve and high-hit correction; no Fourier capacities."""
from fractions import Fraction as F
from math import isqrt,prod,comb
B=4010000000000000000;M=10079503918050280;R=20000;L=4755384658808120-R
P=[p for p in range(17,5001) if all(p%d for d in range(2,isqrt(p)+1))]
K=0;pr=1
for p in P:
    if pr*p>B:break
    pr*=p;K+=1
assert K==12 and pr*P[K]>B
x=[F(1,p-1) for p in P];H=sum(x);e2=(H*H-sum(t*t for t in x))/2;e3=(H**3-3*H*sum(t*t for t in x)+2*sum(t**3 for t in x))/6
print('max hits, last product, next product',K,pr,pr*P[K])
print('ideal H, e2, e3',float(H),float(e2),float(e3))
# Upper elementary symmetric reciprocals of prime p (not p-1), for unrestricted integer multiples.
S=10**32;E=[S]+[0]*K
for p in P:
    for k in range(K,0,-1):E[k]+= -(-E[k-1]//p)
# P_{r,D}(k)=(k-r)(k-r-1)/(r(r+1))*(1-k/D), valid on integers 0..D.
# For k>D use C(k,D+1) correction. All m in [1,B], N even,m odd -> N-m!=0.
# If h is a product of D+1 selected primes and h>B, F_h=0; otherwise F_h<=B/h+1<=2B/h.
# Thus sum binomial(k,D+1)<=2B e_{D+1}(1/p).
def poly(r,D,k):return F((k-r)*(k-r-1),r*(r+1))*(1-F(k,D))
# Expansion into binomial coefficients via integer finite differences.
for r in (1,2,3):
    for D in range(7,K+1):
        vals=[poly(r,D,k) for k in range(4)];coeff=[]
        while vals:coeff.append(vals[0]);vals=[b-a for a,b in zip(vals,vals[1:])]
        assert coeff[0]==1 and coeff[1]<=0 and coeff[2]>=0 and coeff[3]<0
        eta=max((max(0,-poly(r,D,k))/comb(k,D+1) for k in range(D+1,K+1)),default=F(0))
        for k in range(K+1):
            check=poly(r,D,k)+eta*(comb(k,D+1) if k>=D+1 else 0)
            assert check>=int(k==0)
        extra=F(0) if D==K else eta*F(2*B*E[D+1],S)
        low=M*(1+coeff[1]*H+coeff[2]*e2)+extra
        need=(low-L)/(-coeff[3]);bill=low+M*coeff[3]*e3
        print('r,D',r,D,'coeff',tuple(map(str,coeff)),'penalty ceil',-(-extra.numerator//extra.denominator),'needed triple ceil',need.numerator//need.denominator+1,'ideal ratio',float(need/(M*e3)),'ideal margin floor',(L-bill).numerator//(L-bill).denominator)
