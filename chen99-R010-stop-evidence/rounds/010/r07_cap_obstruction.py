"""A local-marginal relaxation obstruction: product law avoiding every large shifted prime.
No claim is made that this measure is a collection of actual rough integers below B.
"""
from fractions import Fraction as F
from math import prod,gcd,isqrt
from r07_joint_audit import B,M,W,CLASSES,L,CFGS,DEPTH,factors
from itertools import product
P=[p for p in range(17,5001) if all(p%r for r in range(2,isqrt(p)+1))]
N=4*10**18+12
assert gcd(N,W)==2 and all(N%p for p in P)
lowers={17:450847059109254,19:391463344436399,23:306660355030573,29:226609879908898,31:207364460255900,37:156666387212425,41:135667021302227,43:126883939035342,47:111662942741853}
for p,n in lowers.items():assert F(M,p-1)>=n
# All support moduli divide lcm(d,e) <= R^2, so contain at most six primes.
assert prod(P[:6]) <= 20000**2 < prod(P[:7])
cell_density=F(M,B)*prod(F(p,p-2) for p in P[:6])
Gmax=max(F(row['G_lo'],row['scale']) for row in DEPTH)
# A stronger universal G bound for arbitrary radius <=20000 and arbitrary excluded primes.
Gfull=sum(F(1,prod(p-1 for p in factors(d))) for d in L)
Gstar=max(Gfull,Gmax)
massmin=min(sum(F(m,cfg['Q']) for m,c in cfg['bins'].values())/cfg['J'] for cfg in CFGS)
cap_density=F(CLASSES,W)*min(F(1),massmin)/Gstar
assert cap_density>cell_density
print('N, support primes',N,len(P))
print('G star, min weighted reciprocal mass',float(Gstar),float(massmin))
print('all CRT class density upper (model), lower (all stored upper caps)',float(cell_density),float(cap_density))
# Product hit law: at p <= cutoff, uniform over all p-1 unit residues;
# at p > cutoff, uniform over the p-2 unit residues other than N mod p.
# For each h, each unit-cell mass <= M / prod(p-2), which is <= every upper cap.
# To evaluate Selberg square, terms only survive for d all of whose factors <= cutoff.
def moment(cutoff):
    ds=[(d,w) for d,w in L.items() if all(p<=cutoff for p in factors(d))]
    scale=10**6
    Q=prod(p-1 for p in P if p<=cutoff)
    ph={d:prod(p-1 for p in factors(d)) for d,a in ds}
    vals=[(d,int(a*scale)) for d,a in ds];v=0
    for i,(d,a) in enumerate(vals):
        for j,(e,b) in enumerate(vals[:i+1]):
            den=ph[d]*ph[e]//ph[gcd(d,e)]
            assert Q%den==0
            v+=(2 if i!=j else 1)*a*b*(Q//den)
    return len(ds),F(v,Q*scale**2)
limit=4755384658808120
for cutoff in (29,47,73,97,149,239,499,997):
    n,v=moment(cutoff)
    val=M*v
    print(cutoff,'surviving weights',n,'moment',float(v),'bill floor',val.numerator//val.denominator,'over coarse lower floor',(val-limit).numerator//(val-limit).denominator,flush=True)
    if cutoff==47:assert val>limit
