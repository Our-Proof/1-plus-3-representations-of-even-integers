"""Independent mask reconstruction and exact prime pairs for the nine-pair subcertificate."""
import argparse
from itertools import combinations
import json
from pathlib import Path

from lead_blocks import certificate,certify_primes
from r08_move_patch import probable

ROOT=Path(__file__).resolve().parent
A,B=401*10**16,402*10**16
PAIRS=((11,13),(13,17),(11,17),(17,19),(13,19),(11,19),(17,23),(19,23),(13,23))
PATCH=ROOT/'lead_402_patch.json'


def get(file):
    return json.loads((ROOT/file).read_text())


def uncovered():
    inputs=get('r08-layer402.json')
    qs=inputs['qs']
    s=list(map(int,inputs['single']))
    pair=[[int(x) for x in row] for row in inputs['pair']]
    base=int(inputs['gross'])-sum(s)+sum(map(sum,pair))
    assert base==int(inputs['empty'])
    lower={int(k):int(v) for k,v in get('r08-lower402.json').items()}
    extras=get('r08-pairs402.json')
    pair_lower={t:int(extras[','.join(map(str,t))]) for t in PAIRS}
    loss=[s[i]-sum(pair[max(i,j)][min(i,j)] for j in range(len(qs)) if i!=j) for i in range(len(qs))]
    missing=set()
    masks=0
    def visit(indices,divisor):
        nonlocal masks
        first=(A+divisor-1)//divisor*divisor
        if first>B:
            return
        masks+=1
        factors=tuple(qs[i] for i in indices)
        lo=max([lower[0]]+[lower[p] for p in factors]+[pair_lower.get(t,0) for t in combinations(factors,2)])
        cap=base+sum(loss[i] for i in indices)+sum(pair[j][i] for i,j in combinations(indices,2))
        if lo<=(cap+999999)//10**6+21416854202:
            assert (B-first)//divisor<20
            missing.update(range(first,B+1,divisor))
        for i in range(indices[-1]+1 if indices else 0,len(qs)):
            if qs[i]*divisor>B:
                break
            visit(indices+(i,),qs[i]*divisor)
    visit((),210)
    assert masks==316286
    return sorted(missing)


def build(numbers):
    pairs=[]
    for n in numbers:
        for p in range(3,5000,2):
            if probable(p) and probable(n-p):
                pairs.append([n,p])
                break
        else:
            raise ValueError(n)
    nodes=certificate(p for n,q in pairs for p in (q,n-q))
    return dict(pairs=pairs,lucas=nodes)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--build',action='store_true')
    args=parser.parse_args()
    numbers=uncovered()
    assert len(numbers)==213
    if args.build:
        data=build(numbers)
        PATCH.write_text(json.dumps(data,separators=(',',':'))+'\n')
    data=json.loads(PATCH.read_text())
    assert [n for n,_ in data['pairs']]==numbers
    proven=certify_primes(data['lucas'])
    assert all(p in proven and n-p in proven for n,p in data['pairs'])
    print('Nine-pair audit:',len(numbers),'patched targets,',len(proven),'prime nodes.',flush=True)
