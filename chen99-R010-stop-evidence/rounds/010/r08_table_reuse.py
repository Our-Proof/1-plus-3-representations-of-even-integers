"""Check an earlier certificate on a new family without new prime histograms."""
from pathlib import Path
from itertools import combinations
from math import prod
import json,sys
R=Path(__file__).resolve().parent
sys.path.insert(0,str(R.parent/'009'))
from r08_scale_masks import load
from r08_mask_certificate import count

def check(forced,forbidden=()):
    A,B=401*10**16,402*10**16
    poly=load(json.loads((R/'r08-layer30.json').read_text()))
    Q,S,P,base=poly
    lower={}
    for name in ('r08-lower30.json','r08-lower30-17.json','r08-lower30-add.json','r08-lower30-last.json','r08-lower30-complement.json','r09-lower30-pairs.json'):
        if (R/name).exists():
            lower.update({frozenset(map(int,k.split(','))):int(v) for k,v in json.loads((R/name).read_text()).items()})
    forced=set(forced);forbidden=set(forbidden)|{7}
    optional=sorted(set(Q)-forced-forbidden);first=prod(forced)*30
    ncover=count(A,B,(first,),forbidden);checks=0;minimum=None
    for k in range(len(optional)+1):
        if first*prod(optional[:k])>B:break
        for tail in combinations(optional,k):
            d=first*prod(tail)
            if (A-1)//d==B//d:continue
            F=forced|set(tail);G=[j for j,q in enumerate(Q) if q not in F]
            high=int(base)+sum(S[q] for q in range(len(Q)) if q not in G)-sum(P[j][i] for j in range(len(Q)) for i in range(j) if j not in G or i not in G)
            lb=max([0]+[v for a,v in lower.items() if a<=F])
            net=lb-(high+999999)//1000000-21416854202
            if minimum is None or net<minimum[0]:minimum=(net,sorted(F))
            checks+=1
    print(sorted(forced),sorted(forbidden),checks,ncover,minimum)
if __name__=='__main__':check(map(int,sys.argv[1].split(',')))
