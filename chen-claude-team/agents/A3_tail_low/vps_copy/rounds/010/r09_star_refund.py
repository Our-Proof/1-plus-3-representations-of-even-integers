"""Reconstruct star refund from full-cell moments and selected-cell lower moments."""
import json
from pathlib import Path
p=Path(__file__).parent
read=lambda n:json.loads((p/n).read_text())
old=read('r08-layer30.json');new=read('r08-star-refund40.json');low=read('r08-lower30-sol-pairs.json')
Q=old['qs'];s=dict(zip(Q,map(int,old['single'])));gross=int(old['gross']);pair=old['pair'];scale=old['scale']
assert all(old[k]==new[k] for k in ('qs','z','T','scale','gross','rows'))
M={q:int(v) for q,v in new['single']};loss={q:M[q]-s[q] for q in M};assert loss=={q:int(v) for q,v in new['loss']}
assert all(x>=0 for x in loss.values())
triples=[]
for q,r,t,val in new['star']:
    assert q==7 and len({q,r,t})==3
    val=max(0,int(val)-loss[q]-loss[r]-loss[t]);triples.append((q,r,t,val))
assert triples==[(q,r,t,int(v)) for q,r,t,v in new['selected']]
assert len(set((q,min(r,t),max(r,t)) for q,r,t,v in triples))==len(triples)
F={19,23};debit=sum(v for q,r,t,v in triples if not {q,r,t}&F)
assert debit==int(new['debit'])
G=[i for i,q in enumerate(Q) if q not in F]
raw=gross-sum(s[Q[i]] for i in G)+sum(int(pair[i][j]) for i in G for j in G if j<i)
ceil=lambda x:(x+scale-1)//scale
new_upper=ceil(raw-debit);old_upper=ceil(raw)
net=int(low['19,23'])-new_upper-21416854202
print('loss',loss,'selected',triples,'refund',debit,'old/new upper',old_upper,new_upper,'net',net)
assert net>=21892777470107
# Pure Boolean validation: enumerate the star's 5 active events and the
# number of additionally active events outside the star (all possible).
active=sorted(M)
for mask in range(1<<len(active)):
    E={q for j,q in enumerate(active) if mask>>j&1}
    triple=sum({q,r,t}<=E for q,r,t,v in triples)
    for j in range(len(Q)-len(active)+1):
        k=len(E)+j;assert 1-k+k*(k-1)//2-triple>=int(k==0)
