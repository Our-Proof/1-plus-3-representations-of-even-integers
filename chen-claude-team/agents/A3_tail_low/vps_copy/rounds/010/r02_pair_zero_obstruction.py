"""A pairwise-ideal CRT law with no exact single hits and a large void probability."""
from fractions import Fraction as Q
from math import isqrt,prod,gcd
from pathlib import Path
import json
P=[p for p in range(17,5001) if all(p%d for d in range(2,isqrt(p)+1))]
M=10079503918050280;B=401*10**16;L=4755384658808120
x=[Q(1,p-1) for p in P];H=sum(x);e2=(H*H-sum(v*v for v in x))/2
d=[v*(H-v-1) for v in x]
assert min(d)>0
t=sum(d)/3;assert t==(2*e2-H)/3
Y=[v/t for v in d]
assert max(Y)<1 and sum(Y)==3
assert (H-1)**2<t and (H-1)**3<t*t
pair_mass=e2-3*t;zero=1-e2+2*t
assert pair_mass>0 and zero>0 and pair_mass+t+zero==1
assert zero==1-H+e2-t and zero*M>L
print('primes; H, e2, t, max y',len(P),float(H),float(e2),float(t),float(max(Y)),flush=True)
print('pair joint triple / ideal joint factor upper',float((H-1)**2/t))
print('triple joint / ideal factor upper',float((H-1)**3/t**2))
print('probabilities: void, exact one, exact two, exact three',float(zero),0,float(pair_mass),float(t))
print('void lower bill',zero.numerator*M//zero.denominator,'strict excess floor',(zero*M-L).numerator//(zero*M-L).denominator)
# Capacity compatibility for existing squarefree auxiliary support moduli; no actual integer realization asserted.
assert gcd(4*10**18+12,30030)==2 and all((4*10**18+12)%p for p in P)
assert 30000**2<prod(P[:7]); model=Q(M,B)*prod(Q(p,p-2) for p in P[:6])
HERE=Path(__file__).resolve().parent
G=max(Q(r['G_lo'],r['scale']) for r in json.loads((HERE/'r02_inner.json').read_text()))
# The full short support at R<=30000 itself gives a smaller G bound.
ph={1:1}
for p in P:
    for v,a in list(ph.items()):
        if v*p<=30000:ph[v*p]=a*(p-1)
assert sum(Q(1,a) for a in ph.values())<G
ratio=min(sum(Q(v[0],r['Q']) for v in r['bins'].values())/r['J'] for p in HERE.glob('r02_factor_cap*.json') for r in [json.loads(p.read_text())])
cap=Q(1485,30030)*min(1,ratio)/G
assert model<cap
print('capacity model upper, original cap lower',float(model),float(cap))
# Illustrative exact dependent-rounding path: choose each +alpha branch with its
# rational conditional probability (we do not need to enumerate exponential paths).
y=Y[:];steps=0
while True:
    frac=[j for j,v in enumerate(y) if 0<v<1]
    if not frac:break
    assert len(frac)>=2
    i,j=frac[:2];a=min(1-y[i],y[j]);b=min(y[i],1-y[j]);prob=b/(a+b)
    assert prob*(y[i]+a)+(1-prob)*(y[i]-b)==y[i]
    assert prob*(y[j]-a)+(1-prob)*(y[j]+b)==y[j]
    assert prob*(y[i]+a)*(y[j]-a)+(1-prob)*(y[i]-b)*(y[j]+b)==y[i]*y[j]-a*b
    y[i]+=a;y[j]-=a;steps+=1
    assert 0<=y[i]<=1 and 0<=y[j]<=1 and (y[i] in (0,1) or y[j] in (0,1))
assert sum(y)==3 and steps<=len(P)
print('one rational dependent rounding path',steps,[p for p,v in zip(P,y) if v])
