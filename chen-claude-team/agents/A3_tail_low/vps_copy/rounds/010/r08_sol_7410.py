"""Replay 7410 family by direct complement sums and selected star refunds."""
from pathlib import Path
from itertools import combinations
from math import prod
import json
R=Path(__file__).resolve().parent
A,B=401*10**16,402*10**16
FOUR=21_416_854_202
p=json.loads((R/'r08-layer30.json').read_text())
Q=p['qs'];g=int(p['gross']);s=list(map(int,p['single']));P=[list(map(int,r)) for r in p['pair']]
assert g-sum(s)+sum(map(sum,P))==int(p['empty'])
L={}
for file in ['r08-lower30.json','r08-lower30-add.json','r08-lower30-17.json','r08-lower30-last.json','r09-lower30-pairs.json','r08-lower30-complement.json','r08-lower30-sol-6630.json','r08-lower30-sol-7410.json','r08-lower30-sol-pairs.json']:
    for k,v in json.loads((R/file).read_text()).items():
        L[frozenset(map(int,k.split(',')))]=int(v)
star=json.loads((R/'r08-star-refund40.json').read_text())['selected']
forced={13,19};forbidden={7,11};step=30*prod(forced)
optional=sorted(set(Q)-forced-forbidden)
minimum=None;checks=0
for k in range(len(optional)+1):
    if step*prod(optional[:k])>B:break
    for seq in combinations(optional,k):
        d=step*prod(seq)
        if B//d==(A-1)//d:continue
        F=forced|set(seq)
        kept=[j for j,q in enumerate(Q) if q not in F]
        upper=(g-sum(s[j] for j in kept)+sum(P[j][i] for i,j in combinations(kept,2))-sum(int(v) for a,b,c,v in star if not F.intersection((a,b,c)))+999999)//1000000
        lower=max(v for f,v in L.items() if f<=F)
        net=lower-upper-FOUR
        if minimum is None or net<minimum[0]:minimum=(net,tuple(sorted(F)))
        checks+=1
num=sum((-1)**k*(B//(step*prod(seq))-(A-1)//(step*prod(seq))) for k in range(len(forbidden)+1) for seq in combinations(sorted(forbidden),k))
print(checks,num,minimum)
assert checks==41532 and num==1051579998949 and minimum==(10983025950933,(13,19,47,53,59,61,67,71,73))
