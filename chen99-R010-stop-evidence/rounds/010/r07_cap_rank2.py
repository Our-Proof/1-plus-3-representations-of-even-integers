"""A stronger local relaxation: all individual prime marginals are exactly ideal.
A two-component CRT mixture has inflated higher moments and survives every stored cap.
"""
from fractions import Fraction as F
from itertools import combinations
from math import prod
from r07_joint_audit import B,M,W,CLASSES,L,CFGS,DEPTH,factors
from r07_cap_relaxation import phase,LIMIT,PRIMES
alpha=F(6,5)
assert len(PRIMES)==663
Gmax=max(F(row['G_lo'],row['scale']) for row in DEPTH)
Gfull=sum(F(1,prod(p-1 for p in factors(d))) for d in L)
minmass=min(sum(F(m,cfg['Q']) for m,c in cfg['bins'].values())/cfg['J'] for cfg in CFGS)
assert prod(PRIMES[:6])<=20000**2<prod(PRIMES[:7])
# Upper density M alpha^(k-1)/phi(h) for a class hitting at least one prime,
# since P(inflated branch)=1/alpha, nonhit residues have <=1/(p-1) in that branch.
# Classes hitting no prime under either branch are bounded by M/prod(p-2).
nohit=F(M,B)*prod(F(p,p-2) for p in PRIMES[:6])
cap5=F(CLASSES,W)*minmass/Gmax
for k in range(1,6):
    hit=F(M,B)*alpha**(k-1)*prod(F(p,p-1) for p in PRIMES[:k])
    print('k, hit high, no-hit high, cap lower',k,float(hit),float(nohit),float(cap5))
    assert max(hit,nohit)<cap5
# Enumerate every possible six-factor modulus under R^2, not merely actual Fourier support.
P6=[p for p in PRIMES if p*prod(PRIMES[:5])<=20000**2]
rows=[]
for fs in combinations(P6,6):
    h=prod(fs)
    if h>20000**2:continue
    g=max(F(row['G_lo']-sum(row['G_remove_hi'][str(p)] for p in fs),row['scale']) for row in DEPTH)
    # Other tables at D<=20000 have G <= Gfull before any exclusions.
    g=max(g,Gfull)
    cap=F(CLASSES,W)*minmass/g
    hit=F(M,B)*alpha**5*prod(F(p,p-1) for p in fs)
    assert max(hit,nohit)<cap
    rows.append((h,g,cap,hit))
assert len(rows)==12
print('six-factor moduli',len(rows),'max G',float(max(r[1] for r in rows)),'min cap density',float(min(r[2] for r in rows)),'max hit density',float(max(r[3] for r in rows)))
# The all-miss branch has Selberg square identically 1. The other branch is independent.
a,b=phase(0,alpha)
lo=(1-1/alpha)*M+a/alpha
hi=(1-1/alpha)*M+b/alpha
assert lo>LIMIT
print('Selberg bill lower and upper',lo.numerator//lo.denominator,-(-hi.numerator//hi.denominator))
print('exceeds T80 lower by at least',(lo-LIMIT).numerator//(lo-LIMIT).denominator)
