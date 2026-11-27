"""Complete Rtri one-/two-conductor ledger. Partial proof, not a closure claim."""
from fractions import Fraction as F
from itertools import combinations
from math import prod
from bisect import bisect_right,bisect_left
from pathlib import Path
from functools import cache
import json
from r03_A12_tail_kernel import PS,W,PH
from r03_A12_geo_tail import li_int_up,e_pi,M,BUDGET
from r03_A3_smallmod import li_interval_lower
from r03_directional import logb,sqrt_hi,ceilq,floorq
from r03_A12_geo_direct import cap,menu
HERE=Path(__file__).resolve().parent
NA=2650655;ML=277889555726541;MU=278192166861821
L=30000;U=8888888888;LC=U-L-1
WPS=(3,5,7,11,13)
# Uniform endpoint errors valid for all squarefree q<=1e5; endpoints <=1e11.
LL=li_interval_lower(L,U);UU=li_int_up(L,U);E=e_pi(L)+e_pi(U)
TE=F('2.072')*(sqrt_hi(L)+sqrt_hi(U));logU=logb(U)[1]
H=sum(F(1,p-1) for p in PS)
assert 0<H<2
WSETS=[tuple(r for i,r in enumerate(WPS) if mask>>i&1) for mask in range(1<<len(WPS))]
WDATA=[(s,prod(s),prod(r-1 for r in s),prod(r-2 for r in s),
         tuple(r for r in WPS if r not in s)) for s in WSETS]
extra=[p for p,e in menu if e==1]

@cache
def ap(q,phi):
    assert q<=100000
    lo=max(0,ceilq(LL/phi-E),ceilq((F(U-L,phi)-TE)/logU))
    hi=floorq(UU/phi+E)
    assert lo<=hi
    return lo,hi

def upper_prog(q,phi):
    # q odd; c odd in each q class, exact integer progression capacity.
    n=LC//(2*q)+1
    return min(n,ap(q,phi)[1]) if q<=100000 else n

def single_lower(p):
    phi=p-1
    best=0;choice=None
    for s,d,f,a,rem in WDATA:
        q=p*d
        if q>100000:continue
        lo=ap(q,phi*f)[0]
        # For all fixed allowed CRT classes, subtract each one forbidden residue
        # of any remaining wheel factor. Exact union lower, with no independence.
        z=a*(lo-sum(upper_prog(q*r,phi*f*(r-1)) for r in rem))
        if z>best:best=z;choice=s
    return NA*best,choice

def pair_upper(p,q):
    h=p*q;phi=(p-1)*(q-1)
    n=(LC//h+6)//6
    # Only use extra auxiliary primes strictly below p (h's smallest prime).
    k=2+bisect_left(extra,p)
    z=cap(n,k)[1]
    for s,d,f,a,_ in WDATA:
        if h*d>100000:continue
        z=min(z,a*ap(h*d,phi*f)[1])
    return NA*z

def main():
    R=json.loads((HERE/'r03_A12_lowbatch_result.json').read_text())
    assert R['trueab']==NA
    one={r['h']:F(r['best']['num'],r['best']['den']) for r in R['singles']}
    two={r['h']:F(r['best']['num'],r['best']['den']) for r in R['pairs']}
    assert len(one)==sum(p<=97 for p in PS) and len(two)==sum(p*q<=1000 for p,q in combinations(PS,2))
    low={};singles=[F(0),F(0)]
    for p in PS:
        if p in one:
            # Signed exact center bound gives true integer F_p lower.
            lo=max(0,ceilq(F(ML,p-1)-one[p]));cost=one[p]
        else:
            lo,_=single_lower(p);cost=F(MU,p-1)-lo
        low[p]=lo
        singles[0 if p in one else 1]+=(2-H+F(1,p-1))*cost
    print('single exact count',len(one),'all singles signed costs',*[ceilq(v) for v in singles])
    print('single other positive lower count',sum(p not in one and low[p]>0 for p in PS),
          'all F_p lower sum',sum(low.values()),'ideal population lower times H',floorq(ML*H))
    cuts=[0,1001,10001,100001,1000000,10000000,25000001]
    rows=[[0,F(0),F(0)] for _ in range(len(cuts)-1)]
    for p,q in combinations(PS,2):
        h=p*q;phi=(p-1)*(q-1);i=bisect_right(cuts,h)-1
        if h in two:
            v=two[h]
        else:
            # Round positive main upwards and each refundable negative
            # term downwards; avoid one enormous rational denominator.
            U0=pair_upper(p,q)+(MU+phi-1)//phi
            v=U0-low[p]//(q-1)-low[q]//(p-1)
            rows[i][2]+=U0
        rows[i][0]+=1;rows[i][1]+=v
    total=sum(singles)+sum(r[1] for r in rows)
    Q=F(BUDGET*ML,M)
    for i,(n,v,u0) in enumerate(rows):
        print('pair band',cuts[i],cuts[i+1],n,'primitive upper',ceilq(v),'unrefunded direct',ceilq(u0))
    print('entire primitive sum upper',ceilq(total),'box quota',floorq(Q),
          'missing reduction',ceilq(total-Q),'factor',float(total/Q))
    print('low signed segment (all p<=97 and h<=1000) cost',ceilq(singles[0]+rows[0][1]),
          'box quota fraction',float((singles[0]+rows[0][1])/Q))
if __name__=='__main__':main()
