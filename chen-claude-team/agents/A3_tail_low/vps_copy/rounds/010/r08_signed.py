"""Discard the base-7 polynomial and add the conditional modulus 7 by Bonferroni.

The 4.02e18 layer certificate multiplies a nonnegative weight in each rectangle.
The new modulus 7 may be included in the bivariately ranked intersections.
The complete fresh computation is r08_layers.js with primeBase=5.
"""
from pathlib import Path
from itertools import combinations
from math import prod
import json,sys
def actual(u,known):
    q=u['qs'];v=int(u['gross']);G=[i for i,x in enumerate(q) if x not in known]
    return v-sum(int(u['single'][i]) for i in G)+sum(int(u['pair'][j][i]) for i,j in combinations(G,2))
if __name__=='__main__':
    root=Path(__file__).parent
    p=json.loads((root/'r08-layer30.json').read_text())
    l=json.loads((root/'r08-lower30.json').read_text())
    for k,v in l.items():
        F=set(map(int,k.split(',')));mass=(actual(p,F)+999999)//1000000+21416854202
        print(k,int(v),mass,int(v)-mass)
