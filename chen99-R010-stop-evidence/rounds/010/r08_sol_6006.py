"""Entire 6006 multiples, excluding 5, by direct mask complement sums."""
from pathlib import Path
from itertools import combinations
from math import prod
import json
R=Path(__file__).resolve().parent
p=json.loads((R/'r08-layer30.json').read_text());Q=p['qs'];g=int(p['gross']);s=list(map(int,p['single']));P=[list(map(int,r)) for r in p['pair']]
assert g-sum(s)+sum(map(sum,P))==int(p['empty'])
f=json.loads((R/'r08-five-union40.json').read_text());h=json.loads((R/'r08-five-pair-reclaim40.json').read_text());S5=json.loads((R/'r08-star5-scaled40.json').read_text())
assert Q==f['qs']==h['qs']==S5['qs'] and g==int(f['gross'])==int(h['gross'])==int(S5['gross'])
U={q:int(v) for q,v in f['pair']};L5=max(int(f['single']),int(dict(S5['single'])[5]))
for q,delta,vals,H in h['reclaim']:U[q]-=int(H)
assert min(U.values())>=0
T=[(frozenset((b,c)),int(v)) for a,b,c,v,_ in S5['selected']];assert all(a==5 for a,b,c,v,_ in S5['selected'])
L={}
for name in ['r08-lower6-sol.json','r08-lower6-sol-more.json','r08-lower6-sol-6006.json']:
    for k,v in json.loads((R/name).read_text()).items():L[frozenset(int(q) for q in k.split(',') if q)]=int(v)
A,B=401*10**16,402*10**16;step=6006;forced={7,11,13};optional=sorted(set(Q)-forced)
V=json.loads((R/'r08-boundary-moments40.json').read_text());V5=json.loads((R/'r08-boundary5.json').read_text());I=[i for i,q in enumerate(Q) if q not in forced]
D=sum(max(0,int(G)-int(U5)-sum(int(Uq[i]) for i in I)) for (lo,hi,n,G,Uq),(_,_,_,_,U5) in zip(V['groups'],V5['upper5']))
assert D==59798555427435985593
checks=0;minimum=None
for k in range(len(optional)+1):
    if step*prod(optional[:k])>B:break
    for seq in combinations(optional,k):
        d=step*prod(seq)
        if B//d==(A-1)//d:continue
        F=forced|set(seq);I=[i for i,q in enumerate(Q) if q not in F]
        upper=g-sum(s[i] for i in I)+sum(P[j][i] for i,j in combinations(I,2))-L5+sum(U[q] for q in Q if q not in F)-sum(v for pair,v in T if not F.intersection(pair))-D
        net=max(v for key,v in L.items() if key<=F)-(upper+999999)//10**6-21_416_854_202
        if minimum is None or net<minimum[0]:minimum=(net,tuple(sorted(F)))
        checks+=1
num=B//step-(A-1)//step-B//(5*step)+(A-1)//(5*step)
print(checks,num,minimum)
assert checks==68572 and num==1332001332002 and minimum==(67635815758098,(7,11,13,47,53,59,67,71,73,79,83))
