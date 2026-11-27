"""Verify remaining q classes and count their disjoint progression union."""
import json
from functools import lru_cache
from pathlib import Path
A,B=4*10**18,401*10**16
qs=(11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89)
root=Path(__file__).parent
def read(name):return json.loads((root/name).read_text())
@lru_cache(None)
def coprime(n,i):
    if n==0 or i==0:return n
    return coprime(n,i-1)-coprime(n//qs[i-1],i-1)
def targets(i):
    p=qs[i]
    return coprime(B//(210*p),i)-coprime((A-1)//(210*p),i)

def main():
    raw=read('r08_7x_triple_base.json')['bins']
    loss=read('r08_7x_large_loss.json')
    base=read('r08_7x_t16_env_baselines.json')
    pair=read('r08_7x_t16_pairs_large.json')
    count=0
    for i,p in enumerate(qs):
        n=targets(i)
        count+=n
        if p<59:continue
        results=[]
        for key,(u,F) in raw.items():
            a,b=map(int,key.split(','))
            if a!=p:continue
            lower=max(int(base[str(p)]),int(pair.get(key,0)))
            upper=int(u)+21416841962-loss[str(p)]
            results.append((lower-upper,lower,upper,F))
        assert min(results)[0]>0
        print(p,n,min(results))
    remaining=coprime(B//210,len(qs))-coprime((A-1)//210,len(qs))
    assert count+remaining==B//210-(A-1)//210
    print('covered, all 210 multiples, residual',count,count+remaining,remaining)
if __name__=='__main__':main()
