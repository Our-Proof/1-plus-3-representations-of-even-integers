"""Audit scaled clipping correction and exact sparse masks using large 7-star."""
from pathlib import Path
import json,sys
from r09_pair_masks import count
R=Path(__file__).parent
read=lambda n:json.loads((R/n).read_text())
old=read('r08-layer30.json');new=read('r08-star-scaled40.json');lo=read('r08-lower30-sol-pairs2.json')
Q=old['qs'];s=dict(zip(Q,map(int,old['single'])));gross=int(old['gross']);pair=old['pair'];scale=old['scale']
assert all(old[k]==new[k] for k in ('qs','z','T','scale','gross','rows'))
M={q:int(v) for q,v in new['single']};loss={q:M[q]-s[q] for q in M}
assert loss=={q:int(v) for q,v in new['loss']} and all(x>=0 for x in loss.values())
triples=[]
ceil=lambda a,b:(a+b-1)//b
for a,b,c,*v in new['star']:
    tr={a,b,c};assert a==7 and len(tr)==3 and len(v)==4
    vals=[max(0,int(v[0])-sum(loss[q] for q in tr))]
    for m,x in zip((1,2,4),v[1:]):
        cost=sum(ceil(m*loss[q], __import__('math').prod(p-1 for p in tr if p!=q)) for q in tr)
        vals.append(max(0,int(x)-cost))
    triples.append((a,b,c,max(vals),vals))
assert triples==[(a,b,c,int(v),list(map(int,vs))) for a,b,c,v,vs in new['selected']]
assert len({(a,min(b,c),max(b,c)) for a,b,c,*_ in triples})==len(triples)==45
D=sum(v for _,_,_,v,_ in triples);assert D==int(new['debit'])
print('scaled refund, total star triples',D,len(triples))
bound=[(int(g),list(map(int,u))) for a,b,n,g,u in read('r08-boundary-moments40.json')['groups']]
for k in sys.argv[1:] or ['19,29','13,59']:
    F=tuple(map(int,k.split(',')));G=[j for j,q in enumerate(Q) if q not in F]
    raw=gross-sum(s[Q[j]] for j in G)+sum(int(pair[j][i]) for j in G for i in G if i<j)
    rs=sum(v for a,b,c,v,_ in triples if not {a,b,c}.intersection(F))
    rb=sum(max(0,g-sum(u[j] for j in G)) for g,u in bound)
    upper=(raw-rs-rb+scale-1)//scale
    net=int(lo[k])-upper-21416854202
    pts=count(F)
    print(F,'refund-star/boundary',rs,rb,'upper',upper,'net',net,'points',pts,flush=True)
