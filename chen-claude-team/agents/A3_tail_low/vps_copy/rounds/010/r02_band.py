"""Pointwise complete conductor bands by LCM grouping and signed hit counts."""
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import gcd,prod,isqrt
from pathlib import Path
import csv
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'009'))
from r07_spectral_tail import weights,ceildiv,B,W,CLASSES,M
HERE=Path(__file__).resolve().parent
R=20000
K=10**6
UNIT=10**24
HIT={17:450847059109254,19:391463344436399,
     23:306660355030573,29:226609879908898}
DS=weights()
DSMAP={d:(d,l,ph) for d,l,ph,_,_ in DS}
PS=[p for p in range(17,5001) if all(p%k for k in range(2,isqrt(p)+1))]
@cache
def primes(h):
    n=h
    factors=[]
    for p in PS:
        if p*p>n:break
        if n%p==0:
            factors.append(p)
            n//=p
            if n%p==0:return ()
    if n>1:
        if n not in PS:return ()
        factors.append(n)
    return tuple(factors)
@cache
def divs(h):
    ds=[1]
    for p in primes(h):ds += [v*p for v in ds]
    return ds
@cache
def multiple(t):
    if t>R:return []
    return [DSMAP[d] for d in range(t,R+1,t) if d in DSMAP]
def gamma(h):
    # Partition d by the exact gcd(d,h).  Then e ranges over multiples of h/gcd.
    lo=hi=0
    for a in divs(h):
        b=h//a
        col=multiple(b)
        if not col:continue
        for d,l,_ in multiple(a):
            if gcd(d,b)!=1:continue
            for e,k,_ in col:
                if e>d:break
                q=d//gcd(d,e)*e
                n=(UNIT//(K*K))*l*k*(1+(d!=e))
                lo+=n//q
                hi+=ceildiv(n,q)
    return lo,hi
INNER=json.loads((HERE/'r02_inner.json').read_text())
@cache
def cap(t):
    best=min(M,CLASSES*ceildiv(B,W*t))
    ps=primes(t)
    for row in INNER:
        g=row['G_lo']-sum(row['G_remove_hi'][str(p)] for p in ps)
        c=row['C_hi']-max((row['C_remove_lo'][str(p)] for p in ps),default=0)
        if g>0:
            best=min(best,ceildiv(CLASSES*B*row['scale'],W*t*g)+ceildiv(15*c*c,g*g))
    return best
def signed(h,sign):
    """Upper bound sign times the centered Ramanujan sum, per gcd(h,N)."""
    costs=[]
    for j in divs(h):
        a=h//j
        if a==1:
            costs.append(0)
            continue
        flip=sign*(-1)**len(primes(j))
        ph=prod(p-1 for p in primes(a))
        # Keep the coefficient of the unknown population as a single signed rational.
        masscoef=flip*((-1)**len(primes(a))*ph-1)
        mass_lower=max((p-1)*v for p,v in HIT.items())
        pos=ceildiv(masscoef*(M if masscoef>=0 else mass_lower),ph)
        for t in divs(a):
            if t!=1:
                coeff=flip*t*(-1)**len(primes(a//t))
                pos+=coeff*(cap(t) if coeff>0 else HIT.get(t,0))
        if len(primes(a))==2 and flip==1:
            r,s=primes(a)
            u=cap(a)
            tighter=a*u-r*max(HIT.get(r,0),u)-s*max(HIT.get(s,0),u)+ceildiv(M*(ph-1),ph)
            pos=min(pos,tighter)
        costs.append(max(0,pos))
    return costs[0],max(costs)
def band(start,end,output):
    with open(output,'w') as f:
        writer=csv.writer(f,delimiter='\t',lineterminator='\n')
        writer.writerow(('h','gamma_lower_e24','gamma_upper_e24','no_aux_cost','all_masks_cost'))
        for h in range(start,end+1):
            if not primes(h):continue
            lo,hi=gamma(h)
            if lo==hi==0:continue
            fees=[0,0]
            for sig,m in ((1,max(0,hi)),(-1,max(0,-lo))):
                if m:
                    f0,fa=signed(h,sig)
                    fees[0]=max(fees[0],ceildiv(m*f0,UNIT))
                    fees[1]=max(fees[1],ceildiv(m*fa,UNIT))
            writer.writerow((h,lo,hi,*fees))
if __name__=='__main__':
    a,b=map(int,sys.argv[1:3]);band(a,b,HERE/f'r02_band_{a}_{b}.tsv')
