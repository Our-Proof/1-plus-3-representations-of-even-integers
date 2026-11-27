"""Numerical sufficient residue-convolution criterion for the T80 ordinary point budget."""
from fractions import Fraction as F
from math import prod,ceil
from r07_cap_relaxation import M,LIMIT,L,FS,DIV
Q=10**35

def square_bound(weights):
    # Diagonal identity sum_{d,e} w_d w_e / phi(lcm(d,e)).
    z={}
    for d,l in weights.items():
        v=l*F(Q,prod(p-1 for p in FS[d]));lo=v.numerator//v.denominator;hi=ceil(v)
        for t in DIV[d]:
            a,b=z.get(t,(0,0));z[t]=a+lo,b+hi
    a=b=0
    for t,(lo,hi) in z.items():
        mul=prod(p-2 for p in FS[t]);a+=mul*(0 if lo<=0<=hi else min(lo*lo,hi*hi));b+=mul*max(lo*lo,hi*hi)
    return F(a,Q**2),F(b,Q**2)
I0,I1=square_bound(L)
B0,B1=square_bound({d:abs(l) for d,l in L.items()})
print('support',len(L),'I0,I1',float(I0),float(I1),'absolute pair coefficient cap',float(B1))
# Bad mass includes 3/4/5 factors. If all truly represented by weighted unit-product
# rectangles (or exact disjoint cells), with total mass <=M, this suffices.
# Reserve R=20000 for small prime addends, because lambda-sieve majorant need not
# hold for p<=R.  Need I+B*epsilon < (LIMIT-R)/M.
margin=F(LIMIT-20_000,M)-I1
print('normalized margin',float(margin),'epsilon ceiling',float(margin/B1))
print('Gram spectral error budget in absolute counts',int(margin*M))
eps=F(1,1)
for z in (F(1,1000),F(1,500),F(1,200),F(1,100),F(1,50),F(1,20)):
    left=M*(I1+B1*z)+20_000
    print('epsilon',z,'excess',ceil(left-LIMIT))
    if left<LIMIT:eps=z
print('simple sufficient epsilon',eps)

# Benchmark only: under independent uniform draws of M unit-residue samples,
# E[E_q]=(phi(q)-1)/M.  The expected weighted dual cost is therefore
# sum |lam_d lam_e|*(phi(q)-2+1/phi(q))/(M B).
# Compute phi(q) term by the signed gcd diagonalization.
Z={}
for d,l in L.items():
    w=abs(l)*prod(p-1 for p in FS[d]);
    for t in DIV[d]:Z[t]=Z.get(t,F(0))+w
s_phi=F(0)
for t,v in Z.items():
    s_phi+=prod(F(2-p,p-1) for p in FS[t])*v*v
s0=sum(abs(l) for l in L.values())**2
random_hi=(s_phi-2*s0+B1)/(M*B0)
print('independent sampling benchmark E[dual mean] <=',float(random_hi))
assert random_hi>=0

# Stratify the exact unsigned spectral weights by lcm q. Directed pair count
# at unit 1e-15, no array of q or true N-scale triples.
from math import gcd
from bisect import bisect_right
levels=(10**4,10**5,10**6,10**7,10**8,4*10**8+1)
bands=[[0,0,0,0,0] for _ in levels] # absolute coefficient weight, phi(q) term, pair mass
rows=[(d,int(l*10**6),prod(p-1 for p in FS[d])) for d,l in L.items()]
phi={d:f for d,_,f in rows}
assert len(rows)==2182
for i,(d,v,f) in enumerate(rows):
    for e,w,g in rows[:i+1]:
        t=gcd(d,e);q=d*e//t;ph=f*g//phi[t];j=bisect_right(levels,q)
        signed=(1+(e!=d))*v*w;pair=abs(signed)
        z=bands[j];z[0]+=(-(-1000*pair//ph));z[1]+=pair*ph;z[2]+=pair
        z[3]+=(-(-1000*signed//ph));z[4]+=(-(-1000*max(signed,0)//ph))
print('conductor strata (upper unsigned B, expected finite-sampling contribution)')
for level,(b,s,m,si,pos) in zip(levels,bands):
    band_B=F(b,10**15)
    rnd=(F(s-2*m,10**12)+band_B)/(M*B0)
    print('q<',level,'B',float(band_B),'sampling expected',float(rnd),'signed I upper',si/10**15,'positive part upper',pos/10**15)
