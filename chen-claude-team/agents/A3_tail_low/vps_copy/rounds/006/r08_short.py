"""Lower mass of admissible small products with two exact local conditions."""
import sys,json
from fractions import Fraction
from pathlib import Path
from r08_weight import B,prime_list,guaranteed_small,upper_weight

def deficit(omitted,levels=64):
    ps=prime_list(3_000_000)
    aux=[p for p in ps if 7<p<=89 and p not in omitted]
    data=json.loads(Path(__file__).with_name('r08_7x_short.json').read_text())
    counts=[v for q,v in data['counts'].items() if int(q) not in omitted]
    lower=[max(0,n-sum(c[i] for c in counts)) for i,n in enumerate(data['base'])]
    small=guaranteed_small(ps,aux,32,True,(data['edges'],lower),levels)
    cap=upper_weight((32*(B-2)+33)//34,Fraction(4284,100))
    return sum((min(cap,(j+1)*10**6//levels)-(j*10**6+levels-1)//levels)*s for j,s in enumerate(small,1))//10**6

if __name__=='__main__':
    if sys.argv[1:]==['--edges']:
        edges=[40000]
        while edges[-1]<3000000:edges.append(min(3000000,33*edges[-1]//32))
        print(json.dumps([[t,'0'] for t in edges],separators=(',',':')))
    else:
        print(deficit(set(map(int,sys.argv[1:]))))
