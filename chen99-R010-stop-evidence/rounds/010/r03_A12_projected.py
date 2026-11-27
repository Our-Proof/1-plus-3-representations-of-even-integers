"""Retain selected wheel phases in actual c-AP LP; all untracked phases min/max."""
from array import array
from fractions import Fraction as F
from math import gcd,prod
from itertools import combinations
from r03_A12_centered import (A,B,K,X,W,low_pairs,pi_ap_bounds,logb,ceilq,floorq,
    WPS,DIMS,PH,STEPS,WI,complement,total_upper,signed_min,pop_bounds)

COORDS=[tuple((v//s)%d for s,d in zip(STEPS,DIMS)) for v in range(PH)]


def proj_info(h,phi):
    masks=[]
    for mask in range(1<<len(WPS)):
        t=prod(p for i,p in enumerate(WPS) if mask>>i&1)
        if h*t>100000:continue
        if phi>100:
            # A bounded selection of small and maximal combined moduli.
            # This is a set of valid proposals, not an optimality claim.
            if mask not in (0,1,3,7,11,19,13,21,25,6,10,18):continue
        ps=tuple(p for i,p in enumerate(WPS) if mask>>i&1)
        ids=[i for i in range(len(WPS)) if mask>>i&1]
        nds=[DIMS[i] for i in ids];stride=[prod(nds[:k]) for k in range(len(ids))]
        mapv=[sum(coord[i]*s for i,s in zip(ids,stride)) for coord in COORDS]
        n=prod(nds)
        assert len(set(mapv))==n
        masks.append((ps,t,n,mapv,[],[]))
    return masks


def projected(h,ps,vals,ws,g0):
    units=[u for u in range(1,h) if gcd(u,h)==1];phi=len(units)
    idx=[-1]*h
    for i,u in enumerate(units):idx[u]=i
    raw=array('I',[0])*(phi*PH)
    for m,w in zip(vals,ws):raw[idx[m%h]*PH+WI[w]]+=1
    assert sum(raw)==len(vals)
    projs=proj_info(h,phi);check=[0]*PH
    for i in range(phi):
        row=complement(raw[i*PH:(i+1)*PH])
        signed=[phi*x-y for x,y in zip(row,g0)]
        for j,x in enumerate(row):check[j]+=x
        m=min(signed);M=max(signed)
        for _,_,n,mapv,lows,highs in projs:
            if n==1:lows.append(m);highs.append(M);continue
            a=[M]*n;b=[m]*n
            for v,x in zip(mapv,signed):
                if x<a[v]:a[v]=x
                if x>b[v]:b[v]=x
            lows.extend(a);highs.extend(b)
    assert check==g0
    results=[]
    for wheel,t,n,_,a,b in projs:
        assert len(a)==len(b)==phi*n
        lo,hi,tlo,_=pi_ap_bounds(h*t,ps+wheel);thi=total_upper()
        lower=F(signed_min(a,lo,hi,tlo,thi),phi)
        upper=F(-signed_min([-x for x in b],lo,hi,tlo,thi),phi)
        results.append((lower,upper,wheel,h*t))
    return max(results,key=lambda z:z[0]),min(results,key=lambda z:z[1]),results


def main():
    import sys
    hps=tuple(map(int,sys.argv[1:])) if len(sys.argv)>1 else (17,)
    h=prod(hps)
    vals,ws=low_pairs();raw=[0]*PH
    for w in ws:raw[WI[w]]+=1
    g0=complement(raw);Mlo,Mhi=pop_bounds(g0,W,WPS)
    print('M_R bounds',Mlo,Mhi,'h',h,flush=True)
    bestl,bestu,rows=projected(h,hps,vals,ws,g0)
    for l,u,t,q in rows:
        print('q',q,'T',t,'lower/upper',floorq(l),ceilq(u),flush=True)
    phi=prod(p-1 for p in hps)
    print('BEST lower',floorq(bestl[0]),bestl[2], 'relative deficit',float(max(0,-bestl[0])*phi/Mlo),
          'BEST upper',ceilq(bestu[1]),bestu[2], 'relative excess',float(max(0,bestu[1])*phi/Mlo),flush=True)

if __name__=='__main__':main()
