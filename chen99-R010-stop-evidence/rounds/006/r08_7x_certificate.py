"""Merge two-divisor upper/lower tables, and count disjoint actual targets."""
import json
from itertools import combinations
from math import prod
from pathlib import Path
import sys

base=Path(__file__).parent
def read(name): return json.loads((base/name).read_text())
A,B=4*10**18,401*10**16
q4=21416841962

def main():
    gross=read('r08_7x_all.json')['bins']
    weight=read('r08_7x_weighted.json')
    if '--rebuild' in sys.argv:
        from r08_7x_weight import all_weights
        assert all_weights()==weight
    low=read('r08_7x_first_lower.json')
    extras=base/'r08_7x_more.json'
    if extras.exists():low.update(read(extras.name))
    extras=base/'r08_7x31_lower.json'
    if extras.exists():low.update({'31,'+q:v for q,v in read(extras.name).items()})
    primes=(11,13,17,19,23,29,31,37)
    for p in (19,23,29,31):
        rows=[]
        for key,(v,mask) in gross.items():
            if not key.startswith(str(p)+','):continue
            lower=int(low.get(key,low[f'{p},0']))
            rows.append((key,lower,int(v)+q4,weight[key],mask))
        ordinary=min(rows,key=lambda row:row[1]-row[2])
        sharp=min(rows,key=lambda row:row[1]-row[3])
        former=primes[:primes.index(p)]
        count=0
        for k in range(len(former)+1):
            for subset in combinations(former,k):
                d=210*p*prod(subset)
                count+=(-1)**k*(B//d-(A-1)//d)
        print(p,count,ordinary[1]-ordinary[2],sharp[1]-sharp[3],sharp)
if __name__=='__main__':main()
