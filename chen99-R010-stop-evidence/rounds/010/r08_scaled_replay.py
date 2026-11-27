"""Recompute expanded selected-star lower numerators and combine boundary refunds."""
from pathlib import Path
from math import prod
from itertools import combinations
import json,sys
R=Path(__file__).resolve().parent
p=json.loads((R/'r08-layer30.json').read_text());Q=p['qs'];S=list(map(int,p['single']));P=[list(map(int,r)) for r in p['pair']];G=int(p['gross']);assert int(p['empty'])==G-sum(S)+sum(map(sum,P))
s=json.loads((R/'r08-star-scaled40.json').read_text());assert s['qs']==Q and int(s['gross'])==G
loss={q:int(M)-S[Q.index(q)] for q,M in s['single']};assert min(loss.values())>=0
assert loss=={q:int(x) for q,x in s['loss']}
D=[]
for a,b,c,*whole in s['star']:
    T={a,b,c};vals=[]
    for k,w in enumerate(map(int,whole)):
        if k==0:fee=sum(loss[q] for q in T)
        else:
            m=1<<(k-1);fee=0
            for q in T:
                den=prod(r-1 for r in T-{q});fee+=(m*loss[q]+den-1)//den
        vals.append(max(0,w-fee))
    D.append([a,b,c,str(max(vals)),list(map(str,vals))])
assert D==s['selected'] and int(s['debit'])==sum(int(v) for a,b,c,v,_ in D)
print('star count/positive/total',len(D),sum(int(v)>0 for a,b,c,v,_ in D),s['debit'])
bound=json.loads((R/'r08-boundary-moments40.json').read_text());assert bound['qs']==Q and int(bound['raw'])==G
L={}
for name in ['r08-smallz-lower.json','r08-lower30.json','r08-lower30-sol-pairs.json','r08-lower30-sol-pairs2.json']:
    for k,v in json.loads((R/name).read_text()).items():L[frozenset(int(q) for q in k.split(',') if q)]=int(v if isinstance(v,str) else dict(v)[40000])
for key in sys.argv[1:] or ['19,29','13,59','11','13']:
    F={int(q) for q in key.split(',') if q};I=[i for i,q in enumerate(Q) if q not in F]
    upper=G-sum(S[i] for i in I)+sum(P[j][i] for i,j in combinations(I,2))
    star=sum(int(v) for a,b,c,v,_ in D if not F.intersection((a,b,c)))
    boundary=sum(max(0,int(g)-sum(int(U[i]) for i in I)) for lo,hi,n,g,U in bound['groups'])
    net=max(v for k,v in L.items() if k<=F)-(upper-star-boundary+999999)//1000000-21_416_854_202
    print(key or 'empty',upper,star,boundary,net)
