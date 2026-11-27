"""Exact arithmetic audit of sub-box invalid-survivor refund coefficients."""
from pathlib import Path
import json
p=Path(__file__).parent
read=lambda f:json.loads((p/f).read_text())
old=read('r08-layer30.json');b=read('r08-boundary-moments40.json')
assert all(old[k]==b[k] for k in ('z','T','qs','scale')) and int(old['gross'])==int(b['raw'])
Q=b['qs'];groups=[];last=0
for a,h,n,g,u in b['groups']:
    g=int(g);u=list(map(int,u));assert a>=last and h>a and n>0 and len(u)==len(Q) and all(0<=v<=g for v in u)
    last=h;groups.append((g,u))
assert sum(g for g,u in groups)==int(b['bad'])
assert int(b['bad'])<int(b['raw'])
for F in (set(),{11},{13},{17},{19,23}):
    idx=[j for j,q in enumerate(Q) if q not in F]
    refund=sum(max(0,g-sum(u[j] for j in idx)) for g,u in groups)
    print(sorted(F),refund,refund//b['scale'],refund%b['scale'])
print('groups',len(groups),'raw,invalid',b['raw'],b['bad'])
