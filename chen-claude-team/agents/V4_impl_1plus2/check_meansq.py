import itertools, cmath, math
from math import gcd
def isp(n): return n>1 and all(n%d for d in range(2,int(n**.5)+1))
def prim_root(q):
    for g in range(2,q):
        x=1;seen=set()
        for _ in range(q-1):
            x=x*g%q; seen.add(x)
        if len(seen)==q-1: return g
    return 1 if q==2 else None
def dlog_table(q):
    g=prim_root(q); t={};x=1
    for k in range(q-1):
        t[x]=k; x=x*g%q
    return t
def factor(n):
    out=[];d=2
    while n>1:
        if n%d==0: out.append(d); n//=d
        else: d+=1
    return out
def phi(n):
    r=1
    for p in factor(n): r*=p-1
    return r
def run(v,u,window,wt):
    pv=factor(v); pu=factor(u)
    tabs={q:dlog_table(q) for q in pv+pu}
    primes=[p for p in window if gcd(p,v*u)==1]
    # characters: tuples of exponents
    ranges=[range(q-1) for q in pv]+[range(1,q-1) for q in pu]
    qs=pv+pu
    tot=0.0; cnt=0
    for ks in itertools.product(*ranges):
        s=0
        for p in primes:
            ang=0.0
            for q,k in zip(qs,ks):
                ang+=2*math.pi*k*tabs[q][p%q]/(q-1)
            s+=wt(p)*cmath.exp(1j*ang)
        tot+=abs(s)**2; cnt+=1
    ms=tot/phi(v*u)    # weight 1/phi(vu) per character
    H=sum(wt(p)**2 for p in primes)
    D=1.0
    for q in pu: D*=(q-2)/(q-1)
    Cu=1.0/phi(u) if u>1 else 1.0
    for q in pu: Cu*=(2-3/q)
    # B: max over d|u of vd*S(vd), S=ordered off-diagonal sum of w w' over p!=p', p≡p' mod vd
    divs=[1]
    for q in pu: divs+= [d*q for d in divs]
    B=0
    for d in divs:
        m=v*d
        S=0.0
        for p in primes:
            for p2 in primes:
                if p!=p2 and (p-p2)%m==0: S+=wt(p)*wt(p2)
        B=max(B,m*S)
    bound=H*D+B*Cu/v
    return ms,H*D,bound,cnt
window=[p for p in range(200,1200) if isp(p)]
worst=0
for v,u in [(1,3),(1,5),(1,15),(3,5),(5,3),(7,15),(1,21),(15,7),(3,35),(1,105),(11,1),(9//3,1),(5,21)]:
    for nm,wt in (('1',lambda p:1.0),('p^-1/2',lambda p:p**-.5)):
        ms,diag,bound,cnt=run(v,u,window,wt)
        print(f'v={v} u={u} wt={nm}: meansq={ms:.4f} diag HD={diag:.4f} bound(21)={bound:.4f} ok={ms<=bound+1e-9} chars={cnt}')
