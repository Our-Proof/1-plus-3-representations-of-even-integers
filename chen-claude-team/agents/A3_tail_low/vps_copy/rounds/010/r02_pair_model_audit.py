"""Independent direct LCM expansion + capacity proof for the exact pair-moment CRT law."""
from fractions import Fraction as Q
from math import gcd,prod,isqrt
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'009'))
from r07_spectral_tail import weights
P=[p for p in range(17,5001) if all(p%d for d in range(2,isqrt(p)+1))]
assert len(P)==663
M=10079503918050280;B=401*10**16;L=4755384658808120;N=4*10**18+12
assert gcd(N,30030)==2 and all(N%p for p in P)
c=Q(3,20);xs=[Q(1,p-1) for p in P]
H=sum(xs);H2=sum(x*x for x in xs);H3=sum(x*x*x for x in xs)
e2=(H*H-H2)/2;e3=(H**3-3*H*H2+2*H3)/6
# via Newton identities rather than r07 symmetric-polynomial recursion.
assert c*H<1
single_min=min(1-H+x+c*(e2-x*(H-x)) for x in xs)
zero=1-H+e2-c*e3
assert single_min>0 and zero>0
masses=(zero,H-2*e2+3*c*e3,e2-3*c*e3,c*e3)
assert sum(masses)==1 and min(masses)>0
print('total law exact; masses for 0,1,2,3 hits',*[float(v) for v in masses],flush=True)
D=weights();phi={d:f for d,l,f,a,b in D};assert len(D)==2182
# Independently factor each support d by trial division from all auxiliary primes.
rows=[]
for d,lam,ph,_,_ in D:
    n=d;mask=0;ph2=1
    for i,p in enumerate(P):
        if n%p==0:
            n//=p;assert n%p;mask|=1<<i;ph2*=p-1
        if n==1:break
    assert n==1 and ph2==ph and mask.bit_count()<=3
    rows.append((d,lam,ph,mask))
Gmax=max(sum(Q(1,ph) for d,ph in phi.items()),max(Q(z['G_lo'],z['scale']) for z in json.loads((HERE/'r02_inner.json').read_text())))
ratio=min(sum(Q(v[0],z['Q']) for v in z['bins'].values())/z['J'] for path in HERE.glob('r02_factor_cap*.json') for z in [json.loads(path.read_text())])
model=Q(M,B)*prod(Q(p,p-2) for p in P[:6]);capacity=Q(1485,30030)*min(1,ratio)/Gmax
assert prod(P[:7])>20000**2 and model<capacity
print('all supported unit class densities <=',float(model),'all stored capacity bounds >= min(M, density*B/h), density',float(capacity),flush=True)
# For |union|<=3, direct term expectation weight is (1 if |union|<3 else c)/phi(union).
# Compute coefficients with directed integer scale; no diagonal transform.
scale=10**35;low=[0]*7;hi=[0]*7;counts=[0]*7
for i,(d,a,pd,md) in enumerate(rows):
    for j,(e,b,pe,me) in enumerate(rows[:i+1]):
        k=(md|me).bit_count();counts[k]+=1+(j!=i)
        den=10**12*pd*pe//phi[gcd(d,e)]
        num=scale*a*b*(1+(j!=i))
        low[k]+=num//den;hi[k]+=-(-num//den)
assert sum(counts)==len(D)**2
v0=Q(M,scale)*(sum(low[:3])+c*low[3]);v1=Q(M,scale)*(sum(hi[:3])+c*hi[3]);
assert v0>4862400634159427 and v1<4862400634159428
print('degree term counts',counts,flush=True)
print('degree coefficient intervals rounded',[(float(Q(a,scale)),float(Q(b,scale))) for a,b in zip(low,hi)],flush=True)
print('independent bill floor/ceiling',v0.numerator//v0.denominator,-(-v1.numerator//v1.denominator),'over limit floor',(v0-L).numerator//(v0-L).denominator,flush=True)
