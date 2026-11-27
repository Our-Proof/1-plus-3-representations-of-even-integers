"""Integer-only assembly of real z=20000 layer and independent comparisons."""
import json,sys
from pathlib import Path
p=Path(__file__).parent

def read(name):return json.loads((p/name).read_text())
z=15000 if '--15k' in sys.argv else 20000
L1=read(f'r08-layer30-z{z}.json');L2=read('r08-layer30.json')
four=105769849337864 if z==15000 else 35647076374659
lo=read('r08-smallz-lower.json');lo.update(read('r08-lower30-sol-grid.json'))

def upper(L,F):
    K=[i for i,q in enumerate(L['qs']) if q not in F]
    val=int(L['gross'])-sum(int(L['single'][i]) for i in K)+sum(int(L['pair'][i][j]) for i in K for j in K if j<i)
    if not F:assert val==int(L['empty'])
    z=L['scale'];return (val+z-1)//z

audit=[]
for name,rows in lo.items():
    F=tuple(map(int,name.split(','))) if name else ()
    lower=dict((z,int(x)) for z,x in rows)
    u1=upper(L1,F);u2=upper(L2,F)
    n1=lower[z]-u1-four
    n2=lower[40000]-u2-21416854202
    audit.append((F,u1,n1,n2))
    assert n1<n2
for r in audit:print(*r)
assert len(audit)==14

if z==15000:assert all(x[2]<0 for x in audit)
