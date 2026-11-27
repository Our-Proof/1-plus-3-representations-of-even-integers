"""Two consecutive supported triple conductors, sharing the actual hit at p."""
from itertools import combinations
from fractions import Fraction as F
from math import ceil,gcd,prod
from bisect import bisect_left,bisect_right
import json
from r02_joint import M,HERE,cap,exact_gamma
from r02_band import DS
def nearby(lo,hi):
    ds=[r[0] for r in DS];out=set()
    for d in ds:
        for e in ds[bisect_left(ds,max(d,(lo+d-1)//d)):bisect_right(ds,hi//d)]:
            if gcd(d,e)==1:out.add(d*e)
    return sorted(out)
def bound(p,u,v):
    groups=[(p,*u),(p,*v)];hs=[prod(z) for z in groups]
    gs=[-exact_gamma(h) for h in hs];assert min(gs)>0
    alone=[]
    for group,g,h in zip(groups,gs,hs):
        ph=prod(x-1 for x in group)
        c=F(ph+1,ph)
        pairs=list(combinations(group,2))
        one=c*M+sum((x*y-x-y)*cap(x*y) for x,y in pairs)
        alone.append(g*one)
        # Each single-factor cap and each exact hit-state class also admits this
        # maximizing projected single-frequency assignment of the pair masses.
        assert all(sum(cap(x*y) for y in group if y!=x)<=cap(x) for x in group)
        assert all(cap(x*y)<=(h//(x*y)-2)*cap(h) for x,y in pairs)
        assert M-sum(cap(x*y) for x,y in pairs)<=prod(x-2 for x in group)*cap(h)
    G=sum(gs)
    cross=sum(cap(p*a*b) for a in u for b in v)
    improve=p*(gs[1]*sum(cap(p*a) for a in u)+gs[0]*sum(cap(p*b) for b in v)-G*cross)
    assert improve>0
    for xs,g,h in zip((u,v),gs,hs):
        assert all(g*(p*a-a)-p*G>=0 for a in xs)
        assert g*h>=g*sum(xs)+p*G
    folded=[]
    for group,g in zip(groups,gs):
        partial=[g*M*F(a,a-1) for a in group]
        for a,b in combinations(group,2):
            ph=(a-1)*(b-1)
            partial.append(g*(M*F(ph-1,ph)+(a*b-a-b)*cap(a*b)))
        folded.append(max(partial))
    assert all(v-f>improve for v,f in zip(alone,folded))
    return dict(primes=groups,h=hs,g=[str(x) for x in gs],folded=list(map(ceil,folded)),
                caps={str(t):cap(t) for t in sorted({p*x for x in u+v}|{p*x*y for x in u for y in v})},
                separate=[ceil(x) for x in alone],joint=ceil(sum(alone)-improve),
                save_floor=int(improve),save_int=sum(ceil(x) for x in alone)-ceil(sum(alone)-improve),
                outside_smallest=True)
if __name__=='__main__':
    ans=bound(113,(103,2663),(59,4649))
    ans['actual_in_band']=nearby(*ans['h'])
    assert ans['actual_in_band']==ans['h']
    (HERE/'r02_adjacent.json').write_text(json.dumps(ans,separators=(',',':'))+'\n')
    print(ans)
