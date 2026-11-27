"""Exact population for the sparse two-prime masks, by inclusion/exclusion."""
from math import isqrt,prod
import json
from pathlib import Path
A,B=401*10**16,402*10**16
P=[p for p in range(7,90) if all(p%d for d in range(2,isqrt(p)+1))]

def count(F):
    others=[p for p in P if p not in F]
    D=30*prod(F)
    def rec(i,m):
        c=B//m-(A-1)//m
        for j in range(i,len(others)):
            if m*others[j]>B:break
            c-=rec(j+1,m*others[j])
        return c
    return rec(0,D)

if __name__=='__main__':
    root=Path(__file__).parent
    rows=json.loads((root/'r08-lower30-sol-pairs.json').read_text())
    layer=json.loads((root/'r08-layer30.json').read_text())
    assert layer['qs']==P
    s=list(map(int,layer['single']))
    pair=layer['pair'];gross=int(layer['gross']);scale=layer['scale'];four=21416854202
    total=0
    for key in ('13,23','13,29','13,31','17,19','17,23','19,23'):
        lower=rows[key]
        F=tuple(map(int,key.split(',')))
        I=[i for i,q in enumerate(P) if q not in F]
        weight=gross-sum(s[i] for i in I)+sum(int(pair[i][j]) for i in I for j in I if j<i)
        upper=(weight+scale-1)//scale
        net=int(lower)-upper-four
        points=count(F)
        print(F,'low',lower,'upper',upper,'net',net,'points',points,flush=True)
        if net>0:total+=points
    print('certified total',total,flush=True)
