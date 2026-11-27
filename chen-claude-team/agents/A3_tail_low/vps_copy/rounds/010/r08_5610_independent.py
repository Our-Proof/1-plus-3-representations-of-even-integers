"""Verify the new 5610 family by direct complement dot products for each mask."""
from itertools import combinations
from math import prod
from pathlib import Path
import json
root=Path(__file__).parent
def read(name):return json.loads((root/name).read_text())
p=read('r08-layer30.json')
Q=p['qs'];s=list(map(int,p['single']));P=[[int(c) for c in row] for row in p['pair']]
g=int(p['gross']);assert g==12369471591310959004000
assert g-sum(s)+sum(map(sum,P))==int(p['empty'])
T={}
for name in ['r08-lower30.json','r08-lower30-add.json','r08-lower30-17.json','r08-lower30-complement.json']:
    for k,v in read(name).items():
        T[frozenset(map(int,k.split(',')))]=int(v)
A=401*10**16; B=402*10**16
forced={11,17};optional=[q for q in Q if q not in {7,11,17}]
t=0;least=None
for k in range(len(optional)+1):
    if 5610*prod(optional[:k])>B:break
    for seq in combinations(optional,k):
        d=5610*prod(seq)
        if B//d==(A-1)//d:continue
        t+=1
        F=forced|set(seq)
        survivors=[i for i,q in enumerate(Q) if q not in F]
        upper=g-sum(s[i] for i in survivors)+sum(P[j][i] for i,j in combinations(survivors,2))
        lb=max(v for key,v in T.items() if key<=F)
        e=lb-(upper+999999)//1000000-21416854202
        if least is None or e<least[0]:least=(e,tuple(sorted(F)),lb,(upper+999999)//1000000)
num=B//5610-(A-1)//5610-B//39270+(A-1)//39270
print('patterns, points, lowest (net,mask,weight,triple cap)',t,num,least)
assert t==70525 and num==1527883880825 and least[0]==16764086134127
