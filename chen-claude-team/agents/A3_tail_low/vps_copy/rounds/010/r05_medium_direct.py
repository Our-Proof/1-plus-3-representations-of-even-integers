"""True c-axis progression bound for all ordinary targets, no AP theorem.
Positive primitive-pair error with nonprincipal single-hit negative terms dropped.
"""
from itertools import combinations
from math import isqrt
from fractions import Fraction as F
from bisect import bisect_right
from functools import lru_cache
from r03_A12_tail_kernel import PS
NA=19267339; LC=809630665; MU=214026063039360
# Given ab, c must lie in one h class, be odd, and occupy the one allowed mod3 residue.
# The remaining interval index j has length at most (floor(LC/h)+6)//6.
# Each r=5,7,11,13 removes two distinct residues, each 17..149 removes one
# since c itself is a prime >5000. Here p,q>149 ensures independence.
# Uniform exact extrema for the simultaneous 5,7 exclusions.
base=[(35,0)]*36
for a in combinations(range(5),2):
    for b in combinations(range(7),2):
        x=[0]
        for j in range(70):x.append(x[-1]+(j%5 not in a and j%7 not in b))
        for k in range(36):
            lo=min(x[i+k]-x[i] for i in range(35));hi=max(x[i+k]-x[i] for i in range(35))
            base[k]=(min(base[k][0],lo),max(base[k][1],hi))
assert base[0]==(0,0) and base[35]==(15,15)
menu=[(11,2),(13,2)]+[(p,1) for p in PS if p<=149]
@lru_cache(None)
def cap(n,k):
    if k==0:
        T,r=divmod(n,35);lo,hi=base[r];return 15*T+lo,15*T+hi
    p,e=menu[k-1];lo,hi=cap(n,k-1)
    # Each forbidden progression has length floor/ceil(n/p).  Its earlier
    # constraints transform to residues of same sizes under the affine map.
    l,_=cap(n//p,k-1);_,u=cap((n+p-1)//p,k-1)
    return max(0,lo-e*u),min(hi,hi-e*l)
cuts=[100001,200000,400000,600000,800000,850000,860000,870000,880000,890000,900000,950000,990000,1000000]
rows=[[0]*5 for _ in range(len(cuts)-1)]
for p,q in combinations([p for p in PS if p>149],2):
    h=p*q;i=bisect_right(cuts,h)-1
    if not 0<=i<len(rows):continue
    phi=(p-1)*(q-1);n=(LC//h+6)//6
    _,u=cap(n,len(menu));v=NA*u
    ideal=(MU+phi-1)//phi
    r=rows[i];r[0]+=1;r[1]+=v;r[2]+=ideal;r[3]+=n;r[4]+=u
for i,(cnt,hits,ideal,raw,remain) in enumerate(rows):
    print('band',cuts[i],cuts[i+1],cnt,'true Fpq upper',hits,'m/phi upper',ideal,
          'primitive U',hits+ideal,'fraction global',float(F(hits+ideal,305551331358435)),
          'retained c index fraction',float(F(remain,raw)))
