"""Apply tapered prime weights to all least-two-divisor branches."""
import json
from fractions import Fraction
from pathlib import Path
from r08_weight import B,guaranteed_small,prime_list,upper_weight,weighted
base=Path(__file__).parent

def all_weights():
    ps=prime_list(3_000_000)
    aux=[p for p in ps if 7<p<=89]
    small=guaranteed_small(ps,aux,32,extended=True)
    denominator=Fraction(4284,100)
    cap=upper_weight((32*(B-2)+33)//34,denominator)
    allm=json.loads((base/'r08_7x_all.json').read_text())
    cuts=json.loads((base/'r08_7x_prefix.json').read_text())
    result={}
    for key,(v,F) in allm['bins'].items():
        p,second=map(int,key.split(','))
        if p<17: continue
        prime_prefix=cuts[str(min(p,31))]
        prefix=[(j*B//8,int(x)+(21416841962 if j*B//8>=40000**4 else 0))
                for j,x in enumerate(prime_prefix,1)]
        gross=int(v)+21416841962
        result[key]=weighted(gross,small,prefix,cap,denominator)
    return result
if __name__=='__main__':
    print(json.dumps(all_weights(),separators=(',',':')))
