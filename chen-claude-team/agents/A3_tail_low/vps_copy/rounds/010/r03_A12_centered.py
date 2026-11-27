"""True low-box A1/A2 centered against actual wheel-filtered population.
Every F_h bound is signed relative to M_R(N)/phi(h), not a global M cap.
"""
from array import array
from fractions import Fraction as F
from math import gcd,prod
from itertools import combinations
from functools import lru_cache
from r03_A3_smallmod import A,B,K,X,W,low_pairs,pi_ap_bounds,li_prefix_upper,logb,sqrt_hi,ceilq,floorq,weighted_lower
from r03_directional import P

WPS=(3,5,7,11,13)
DIMS=tuple(p-1 for p in WPS);PH=prod(DIMS)
STEPS=tuple(prod(DIMS[:i]) for i in range(len(DIMS)))
# Use raw residue labels, not character assumptions.
WI=[-1]*W
for w in range(W):
    if gcd(w,W)==1:WI[w]=sum((w%p-1)*s for p,s in zip(WPS,STEPS))
assert len({x for x in WI if x>=0})==PH


def complement(v):
    # Exact axis transforms: total fiber minus the excluded coordinate.
    out=list(v)
    for r,s in zip(DIMS,STEPS):
        block=r*s
        for a in range(0,PH,block):
            for b in range(s):
                i=a+b
                total=sum(out[i:i+block:s])
                for j in range(i,i+block,s):out[j]=total-out[j]
    return out


@lru_cache(maxsize=1)
def total_upper():
    # BMOR Theorem1.9 ordinary q=1, x<=1e12.  pi(K) exact.
    piK=sum(p<=K for p in P)+1
    return floorq(li_prefix_upper(X)+F('2.734')*sqrt_hi(X)/logb(X)[0])-piK


def signed_min(weights,lo,hi,totlo,tothi):
    """Integer LP min with per-class interval and total interval, signs allowed."""
    n=len(weights);L=max(0,totlo-n*lo);U=min(n*(hi-lo),tothi-n*lo)
    assert 0<=L<=U
    cap=hi-lo
    target=max(L,min(U,cap*sum(w<0 for w in weights)))
    val=lo*sum(weights)
    for w in sorted(weights):
        add=min(cap,target);val+=add*w;target-=add
        if target==0:break
    assert target==0
    return val


def pop_bounds(weights,h,ps):
    lo,hi,tlo,_=pi_ap_bounds(h,ps)
    thi=total_upper()
    return signed_min(weights,lo,hi,tlo,thi),-signed_min([-w for w in weights],lo,hi,tlo,thi)


def centered(h,ps,vals,ws,g0):
    units=[u for u in range(1,h) if gcd(u,h)==1]
    phi=len(units);assert phi==prod(p-1 for p in ps)
    idx=[-1]*h
    for j,u in enumerate(units):idx[u]=j
    raw=array('I',[0])*(phi*PH)
    for m,w in zip(vals,ws):
        i=idx[m%h];j=WI[w];assert i>=0 and j>=0
        raw[i*PH+j]+=1
    assert sum(raw)==len(vals)
    lower=[];upper=[]
    check=[0]*PH
    for i,u in enumerate(units):
        row=complement(raw[i*PH:(i+1)*PH])
        for j,x in enumerate(row):check[j]+=x
        signed=[phi*x-y for x,y in zip(row,g0)]
        lower.append(min(signed));upper.append(max(signed))
    assert check==g0
    lo,hi,tlo,_=pi_ap_bounds(h,ps);thi=total_upper()
    l=F(signed_min(lower,lo,hi,tlo,thi),phi)
    u=F(-signed_min([-x for x in upper],lo,hi,tlo,thi),phi)
    return l,u,min(lower),max(upper)


def main():
    import sys
    prefix=tuple(map(int,sys.argv[1:])) if len(sys.argv)>1 else (17,19)
    assert all(p in P and p>=17 for p in prefix)
    vals,ws=low_pairs();raw=[0]*PH
    for w in ws:raw[WI[w]]+=1
    g0=complement(raw)
    assert sum(g0)==len(vals)*prod(p-2 for p in WPS)
    Mlo,Mhi=pop_bounds(g0,W,WPS)
    print('true-low-box M_R bounds',Mlo,Mhi,'wheel per-c min/max',min(g0),max(g0),'ordinary c pi upper',total_upper(),flush=True)
    lower1=F(0);upper2=F(0);H1=F(0);H2=F(0)
    eps=F('.003813')
    for p in prefix:
        l,u,a,b=centered(p,(p,),vals,ws,g0)
        lower1+=l;H1+=F(1,p-1)
        print('single',p,'F_h-M_R/phi interval',floorq(l),ceilq(u),
              'relative deficit <=',float(max(0,-l)*(p-1)/Mlo), 'phase integer extrema',a,b,flush=True)
    for p,q in combinations(prefix,2):
        l,u,a,b=centered(p*q,(p,q),vals,ws,g0)
        upper2+=u;H2+=F(1,(p-1)*(q-1))
        print('pair',p,q,'F_h-M_R/phi interval',floorq(l),ceilq(u),
              'relative excess <=',float(max(0,u)*(p-1)*(q-1)/Mlo), 'phase integer extrema',a,b,flush=True)
    e1=max(F(0),-lower1);e2=max(F(0),upper2)
    print('prefix',prefix,'e1/e2 caps',ceilq(e1),ceilq(e2),'relative errors',float(e1/(Mlo*H1)),float(e2/(Mlo*H2)) if H2 else 0,
          'signed 2e1+e2 cap',ceilq(-2*lower1+upper2), 'allowance .3813%',floorq(eps*Mlo*(2*H1+H2)),flush=True)

if __name__=='__main__':main()
