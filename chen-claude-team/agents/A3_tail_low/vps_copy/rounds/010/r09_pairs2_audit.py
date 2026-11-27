"""Independent complete old+star+geometric refund assembly on exact double masks."""
from pathlib import Path
import json,sys
from r09_pair_masks import count
R=Path(__file__).parent
load=lambda f:json.loads((R/f).read_text())
L=load('r08-layer30.json');qs=L['qs'];s=list(map(int,L['single']));pair=L['pair'];gross=int(L['gross']);scale=L['scale']
star=[(set((a,b,c)),int(d)) for a,b,c,d in load('r08-star-refund40.json')['selected']]
bound=[(int(g),list(map(int,u))) for a,b,n,g,u in load('r08-boundary-moments40.json')['groups']]
lo=load('r08-lower30-sol-pairs2.json')
total=0
keys=sys.argv[1:] or ['13,37','13,41','13,43','13,47','13,53','17,29','17,31']
for k in keys:
    v=lo[k]
    F=tuple(map(int,k.split(',')))
    G=[j for j,q in enumerate(qs) if q not in F]
    raw=gross-sum(s[j] for j in G)+sum(int(pair[j][i]) for j in G for i in G if i<j)
    rs=sum(d for q,d in star if not q.intersection(F))
    rb=sum(max(0,g-sum(u[j] for j in G)) for g,u in bound)
    upper=(raw-rs-rb+scale-1)//scale
    net=int(v)-upper-21416854202
    n=count(F)
    if net>0:total+=n
    print(F,'refund-star/boundary',rs,rb,'upper',upper,'net',net,'points',n,flush=True)
print('total',total,flush=True)
