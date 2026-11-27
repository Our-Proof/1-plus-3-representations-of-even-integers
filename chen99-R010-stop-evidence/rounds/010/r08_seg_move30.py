"""Segmented BMOR refunds of fixed-support translation cost, exact mask19,29."""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from math import ceil,prod
import json,sys
R=Path(__file__).resolve().parents[1];sys.path.insert(0,str(R/'009'))
import r08_drift_exact as drift
A,B=401*10**16,402*10**16;O=B;X=O-2;drift.N0=O;K=F(4284,100)
Fmask={19,29};Q=(7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89);active=tuple(q for q in Q if q not in Fmask)
# The old scaled-star+boundary certificate on the exact Fmask has this surplus.
MARGIN=16_398_738_293_673
weights=[]
for k in range(len(active)+1):
    h=[F(1,q-1) for q in active[:k]]
    den=sum(h)-sum(a*b for a,b in combinations(h,2))
    weights.append((k,den,k*(k+1)//2))
@lru_cache(None)
def e(x):
    if not x:return F(0)
    assert x>=8_000_000_000
    return F(x,840)/drift.logs(x)[0]
@lru_cache(None)
def exc(a,b):
    fee=e(a)+e(b);best=max([F(0)]+[F(b-a)*d-k*fee for _,d,k in weights])
    return best
@lru_cache(None)
def ref(D,ratio):
    tail=exc(0,D)/K;total=tail;u=D;segments=1
    a,b=ratio.numerator,ratio.denominator
    while u<X:
        v=min(X,max(u+1,u*a//b));theta=exc(u,v)
        # For p>D, log(p/(p-D))/log p decreases with p.
        h=drift.logs(F(v,v-D))[0]/drift.logs(v)[1]
        total+=theta*h/K;u=v;segments+=1
    return tail,total,segments
ratios=(F(11,10),F(6,5),F(5,4),F(4,3),F(3,2),F(2),F(3),F(4))
def fees(D):
    W=drift.costs(D,True,parts=True)[0]  # weighted proof; no unweighted alternative needed
    tail,seg,r,nn=max(((a,b,r,n) for r in ratios for a,b,n in [ref(D,r)]),key=lambda x:x[1])
    return W,ceil(W-tail),ceil(W-seg),r,nn,tail,seg

def count(a,b):
    step=30*prod(Fmask);s=0
    def visit(i,d,sgn):
        nonlocal s
        n=b//d-(a-1)//d
        if not n:return
        s+=sgn*n
        for j in range(i,len(active)):
            if d*active[j]>b:break
            visit(j+1,d*active[j],-sgn)
    visit(0,step,1);return s

if __name__=='__main__':
    Ds=list(map(int,sys.argv[1:])) or [400,500,600,700,800,900,1000,1100,1200]
    for D in Ds:
        D*=10**12
        W,T,S,r,n,_,_=fees(D)
        print(D,W,T,S,str(r),n,MARGIN-S,flush=True)
        if MARGIN>S:print('points',count(O+2,O+D),flush=True)
