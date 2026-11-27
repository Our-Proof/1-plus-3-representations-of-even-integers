"""Audit translated masks separately, including masks with no old representative."""
import argparse,json
from itertools import combinations
from fractions import Fraction
from pathlib import Path
from lead_402_move import N0,read,drift,load
from lead_402_patch import build,certify_primes

HERE=Path(__file__).resolve().parent
RADII=[n*10**14//210*210 for n in (5,7,10,15,20,25,30)]
PATCH=HERE/'lead_402_sparse.json'


def test(radii):
    q,s,p,base=load(read('r08-layer402.json'))
    singles={int(k):int(v) for k,v in read('r08-lower402.json').items()}
    pairs={tuple(map(int,k.split(','))):int(v) for k,v in read('r08-pairs402.json').items()}
    change=[s[i]-sum(p[max(i,j)][min(i,j)] for j in range(len(q)) if j!=i) for i in range(len(q))]
    fees=[drift(d) for d in radii]
    bad=[set() for _ in radii];counts=[0]*len(radii);maximum=[0]*len(radii)
    def walk(i,indices,m,u,lower):
        next_target=(N0//m+1)*m
        if next_target>N0+radii[-1]:
            return
        margin=lower-(u+999999)//10**6-21416854202
        for j,(d,fee) in enumerate(zip(radii,fees)):
            if next_target<=N0+d and margin<=fee:
                size=(N0+d-next_target)//m+1
                counts[j]+=size
                maximum[j]=max(maximum[j],size)
                if counts[j]<=20000:
                    bad[j].update(range(next_target,N0+d+1,m))
        for k in range(i,len(q)):
            if m*q[k]>N0+radii[-1]:
                break
            lo=max([lower,singles[q[k]]]+[pairs.get((q[h],q[k]),0) for h in indices])
            cost=change[k]+sum(p[k][h] for h in indices)
            walk(k+1,indices+(k,),m*q[k],u+cost,lo)
    walk(0,(),210,base,singles[0])
    for j,d in enumerate(radii):
        print(d,fees[j],counts[j],maximum[j],len(bad[j]) if counts[j]<=20000 else 'many',flush=True)
    return [(d,sorted(points)) for d,points,n in zip(radii,bad,counts) if n<=20000]


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--build',action='store_true')
    parser.add_argument('--radius',type=int)
    args=parser.parse_args()
    rows=test([args.radius] if args.radius else RADII)
    if args.build:
        d,points=next((d,p) for d,p in reversed(rows) if len(p)<=1500)
        data=build(points)
        data['span']=d
        PATCH.write_text(json.dumps(data,separators=(',',':'))+'\n')
    if PATCH.exists():
        data=json.loads(PATCH.read_text())
        d=data['span']
        points=dict(rows)[d]
        assert [n for n,_ in data['pairs']]==points
        primes=certify_primes(data['lucas'])
        assert all(p in primes and n-p in primes for n,p in data['pairs'])
        print('extended',N0+d,d//210,len(points),len(primes))
