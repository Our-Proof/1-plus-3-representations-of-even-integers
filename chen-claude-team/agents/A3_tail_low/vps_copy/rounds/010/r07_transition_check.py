"""Small independent coefficient, centered-cell, and factor multiplicity checks."""
from itertools import product
from math import prod,gcd
import r07_transition as t
from r07_spectral_endpoints import conductor

def verify():
    rows=t.weights()
    table={d:w for d,w,*_ in rows}
    lo,hi=23528500,23530500
    with_pairs,_=t.collect(lo,hi,rows)
    with_divisors={h:k for h in range(lo,hi+1) if (k:=conductor(h,table))}
    assert {h:k for h,k in with_pairs.items() if k}==with_divisors
    fs=(17,19,23)
    h=prod(fs)
    units=[u for u in range(h) if gcd(u,h)==1]
    phi=len(units)
    saved=t.M
    t.M=2345
    for mask in range(8):
        n=prod(p for i,p in enumerate(fs) if (mask>>i)&1)
        vals=[prod(p-1 if (n-r)%p==0 else -1 for p in fs) for r in units]
        for sign in (-1,1):
            center=sum(vals)
            target=sorted([sign*(phi*v-center) for v in vals],reverse=True)
            atom=[u for u in target if u>0 for _ in range(2)]
            assert t.cell_cost(fs,sign,2,mask)==sum(atom[:t.M])
    t.M=saved
    b,y,j=24000,59,8
    ps=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]
    tested=0
    for k in (3,4,5):
        for f in product(ps,repeat=k):
            if tuple(sorted(f))!=f or prod(f)>b:continue
            assert sum(sum(p**j*y**(3*i)<y**j*b**i for i in range(j)) for p in f)>=j
            tested+=1
    print(len(with_divisors),'nonzero transition coefficients;',16,'exact signed cell optima;',tested,'factor multisets')
if __name__=='__main__':verify()
