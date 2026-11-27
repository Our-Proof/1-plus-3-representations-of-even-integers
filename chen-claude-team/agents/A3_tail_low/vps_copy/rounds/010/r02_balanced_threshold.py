"""Exact upper tail of small-prime singular-series factor, plus Euler residual."""
from fractions import Fraction as Q
from math import isqrt,prod,factorial
from r02_rv_audit import ld
P=(3,5,7,11,13,17,19,23,29,31,37,41,43,47)
# Enumerate masks, holding exact small-factor values and natural probabilities.
rows=[(Q(1),Q(1),1)]
for p in P:
    rows=[(s*Q(p-1,p-2),w/p,m) for s,w,m in rows]+[(s,w*Q(p-1,p),2*m) for s,w,m in rows]
assert sum(w for s,w,m in rows)==1 and sum(m for s,w,m in rows)==3**len(P)
Bsmall=prod(1+Q(1,p*(p-2)) for p in P)
# Full mean Euler product with conservative integer-series tail.
D=10000;ps=[]
for n in range(3,D+1,2):
    if all(n%p for p in ps if p*p<=n):ps.append(n)
B=prod(1+Q(1,p*(p-2)) for p in ps)/(1-Q(2,D))
C=prod(1+Q(10**6,(p-2)*isqrt(p*10**12)) for p in ps)/(1-Q(41,1000))
assert C<Q('2.5')
assert sum(Q(42)**i/factorial(i) for i in range(100))/42**3>2*10**13
hmin=2*10**13
# L>=42 gives 2 sqrt(2x)/h<3*42³/10^9.
tail=B-Bsmall+3*C*Q(42**3,10**9)
tail=Q(-((-tail*10**9).numerator//(-tail*10**9).denominator),10**9)
print('small-factor cutoff',P[-1],'mask count',len(rows),'Euler total residual cap',tail,flush=True)
# For any G with |G|<=v*n, sum_G S(N)/(h/2) <= b*v*(1+2/h)+ E[(Ssmall-b)_+] + finite discrepancy + tail.
# First moment required for k=ceil(delta*x/L²): 2*(a-delta*(n/h))/(2*twin).
a=Q('.999')*Q('.96')/4*Q(42)/Q('42.7');pop=Q(1,2)+Q(1,hmin);twin=Q('1.320324')
rows.sort(reverse=True)
# compute cumulative weighted sum and finite discrepancy; pick threshold at actual mask values
best={}
for delta in (Q(1,20),Q(1,10),Q(1,5),Q(1,4)):
    target=(a-delta*pop)/twin
    maxv=Q(0);bmax=None
    W=S=Werr=Serr=Q(0)
    old=None
    for s,w,m in rows:
        # before adding this exact-value mask, previous values >=s.
        if s!=old:
            excess=S-s*W+Q(2,hmin)*(Serr-s*Werr)
            v=(target-tail-excess)/(s*(1+Q(2,hmin)))
            if v>maxv:maxv=v;bmax=s
        W+=w;S+=s*w;Werr+=m;Serr+=s*m;old=s
    cert=Q((maxv*10**6).numerator//(maxv*10**6).denominator,10**6)
    print('delta',delta,'density >',cert,'threshold',bmax,flush=True)
