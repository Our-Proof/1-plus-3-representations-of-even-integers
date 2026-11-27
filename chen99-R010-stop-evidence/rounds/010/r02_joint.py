"""Certified coupling of centered Ramanujan frequencies sharing a prime."""
from fractions import Fraction as F
from functools import cache
from math import ceil,gcd,prod
import json
from r02_band import HERE,M,divs,multiple,K,primes
import r02_band as base
from r02_refined import local
CONFIG=[json.loads(p.read_text()) for p in sorted(HERE.glob('r02_factor_cap*.json'))]
@cache
def cap(t):return min(local(t,c,base.cap) for c in CONFIG)
@cache
def exact_gamma(h):
    n=F(0)
    for a in divs(h):
        b=h//a
        if not multiple(b):continue
        for d,ld,_ in multiple(a):
            if gcd(d,b)>1:continue
            for e,le,_ in multiple(b):
                if e>d:break
                n+=F((1+(d!=e))*ld*le*gcd(d,e),d*e)
    return n/(K*K)
def pair(p,a,b):
    hs=(p*a,p*b);gs=tuple(exact_gamma(h) for h in hs);assert all(g>0 for g in gs)
    us=tuple(cap(h) for h in hs);tr=cap(p*a*b)
    cs=tuple(F((p-1)*(v-1)-1,(p-1)*(v-1)) for v in (a,b))
    alone=[g*(c*M+(h-p-v)*u) for g,c,h,v,u in zip(gs,cs,hs,(a,b),us)]
    save=p*(gs[1]*us[0]+gs[0]*us[1]-(gs[0]+gs[1])*tr)
    assert save>0 and all(g*v*(p-1)>p*sum(gs) for g,v in zip(gs,(a,b)))
    combined=sum(alone)-save
    folds=[g*M*max(F(p,p-1),F(v,v-1)) for g,v in zip(gs,(a,b))]
    assert all(alone[i]-folds[i]>save for i in range(2))
    return {'h':hs,'pab':(p,a,b),'gamma':[str(x) for x in gs],'cells':us,'triple_cap':tr,
            'independent_costs':list(map(ceil,alone)),'joint_cost':ceil(combined),
            'integer_saving':sum(map(ceil,alone))-ceil(combined),'real_saving_lower':int(save),
            'worst_single_fold':[ceil(x) for x in folds]}
if __name__=='__main__':
    x=pair(239,4799,4801)
    print(json.dumps(x,indent=2))
    (HERE/'r02_joint.json').write_text(json.dumps(x,separators=(',',':'))+'\n')
