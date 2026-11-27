"""A genuine convolution of three factor laws with perfect pairwise marginals.
Not a true prime-list or Chen counterexample; tests only the dual L2 premise.
"""
from fractions import Fraction as F
from math import prod
from r07_cap_relaxation import L, M
from r07_joint_audit import B
h=17*19*23;phi=16*18*22
N=4*10**18+12
assert N%2==0 and all(N%p for p in (17,19,23))
chi=prod(1 if pow(N%p,(p-1)//2,p)==1 else -1 for p in (17,19,23))
coset=-chi
# Every factor is uniform on the product-character coset sign=coset; others uniform.
# Three independent draws have convolution uniform on coset^3=coset.
# For every modulus q with h|q, density is 2/phi(q) on half of unit classes,
# while q missing any of the three primes has exact uniform class probabilities.
# This matches all first/two-coordinate unit marginals exactly and real product structure.
# q support has at most 6 auxiliary prime factors. Uniform class capacity at worst:
ratio=2*F(M,B)*prod(F(p,p-1) for p in (17,19,23,29,31,37))
assert ratio<F('0.006915675')
# One conjugate ordered pair d,e with lcm h already makes dual mean fail.
d,e=17*19,23;assert d in L and e in L
B_upper=F('4.208322030')
contribution=2*abs(L[d]*L[e])*F(phi-1,phi)/B_upper
print('h, phi, target sign, factor coset',h,phi,chi,coset)
print('uniform class cap coefficient <',float(ratio))
print('one pair lower contribution to dual moment',float(contribution))
assert contribution>F('0.0001403')
# Explicit enumerate all auxiliary h classes; each probability 0 or 2/phi.
from itertools import product as cartesian
from collections import Counter
G=list(cartesian(range(1,17),range(1,19),range(1,23)))
x=[u for u in G if prod(1 if pow(a,(p-1)//2,p)==1 else -1 for a,p in zip(u,(17,19,23)))==coset]
assert len(G)==phi and len(x)==phi//2
for i in range(3):
    for j in range(i+1,3):
        counts=Counter((u[i],u[j]) for u in x)
        assert len(counts)==(16,18,22)[i]*(16,18,22)[j]
        assert len(set(counts.values()))==1
# In particular the distribution of product is the same coset law by group translation.
E=F(phi,len(x))-1;assert E==1
print('all pairwise marginals checked; E_h=',E)

# For this specific law, the ideal Selberg main changes by -kappa_h, where
# kappa_h=sum_{[d,e] divisible by h} lam_d lam_e/phi([d,e]).  Inclusion-exclusion
# over missing primes gives eight sparse diagonal evaluations; this is not
# asserted to exceed the full budget (only supplies a concrete premise obstacle).
from r07_cap_relaxation import FS,DIV,LIMIT
unit=10**35
from math import ceil

def ideal(excluded):
    z={}
    for d,v in L.items():
        if any(p in excluded for p in FS[d]):continue
        r=v*unit/prod(p-1 for p in FS[d]);lo,hi=r.numerator//r.denominator,ceil(r)
        for t in DIV[d]:
            a,b=z.get(t,(0,0));z[t]=a+lo,b+hi
    a=b=0
    for t,(u,v) in z.items():
        mul=prod(p-2 for p in FS[t]);a+=mul*(0 if u<=0<=v else min(u*u,v*v));b+=mul*max(u*u,v*v)
    return F(a,unit*unit),F(b,unit*unit)
from itertools import combinations
ilo,ihi=ideal(set());klo=khi=F(0)
for j in range(4):
    for seq in combinations((17,19,23),j):
        lo,hi=ideal(set(seq))
        if j%2:klo-=hi;khi-=lo
        else:klo+=lo;khi+=hi
print('signed kappa_h interval',float(klo),float(khi))
print('actual Selberg pseudo bill lower/upper',int(M*(ilo-khi)),ceil(M*(ihi-klo)),'budget',LIMIT)
