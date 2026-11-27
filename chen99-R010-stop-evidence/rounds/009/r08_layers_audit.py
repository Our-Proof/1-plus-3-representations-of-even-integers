"""Replay the weighted mask polynomial and count the certified first-two classes."""
from pathlib import Path
from functools import lru_cache
import json,sys
from r08_scale_masks import load,bins
D=Path(__file__).parent
A,B=401*10**16,402*10**16
FOUR=21416854202
def read(name):return json.loads((D/name).read_text())
def run():
    poly=load(read('r08-layer402.json'));Q=poly[0]
    total,groups=bins(poly,A,B)
    lower={tuple(sorted(int(x) for x in key.split(',') if int(x))):int(v) for key,v in read('r08-lower402.json').items()}
    for name in ['r08-pairs402.json','r08-multi402.json']:
        if (D/name).exists():lower.update({tuple(map(int,k.split(','))):int(v) for k,v in read(name).items()})
    @lru_cache(None)
    def count(x,j,skip):
        if x<=0:return 0
        if j==0:return x
        q=Q[j-1]
        if q==skip:return count(x,j-1,skip)
        return count(x,j-1,skip)-count(x//q,j-1,skip)
    def frequency(q,r):
        from math import prod
        d=210*prod(p for p in [q,r] if p)
        end=Q.index(r) if r else len(Q)
        return count(B//d,end,q)-count((A-1)//d,end,q)
    alln=B//210-(A-1)//210;worst=None;bad={}
    for k,u in groups.items():
        qs=set(k)-{0}
        l=max(v for mask,v in lower.items() if set(mask)<=qs)
        net=l-(u+999999)//1000000-FOUR
        if net>0:
            if worst is None or net<worst[0]:worst=(net,k)
        else:bad[k]=[net,frequency(*k)]
    good=alln-sum(n for _,n in bad.values())
    print('masks, groups, covered, total, smallest positive margin',total,len(groups),good,alln,worst)
    print('open groups',bad)
if __name__=='__main__':run()
