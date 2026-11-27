"""Independent 0/1 check of the joint Ramanujan upper polynomial on all phases."""
from fractions import Fraction as F
from math import prod,ceil,gcd
import json
from itertools import product
from pathlib import Path
from r02_joint import M,cap
HERE=Path(__file__).parent
def run():
    cert=json.loads((HERE/'r02_adjacent.json').read_text())
    h1,h2=cert['h'];p=gcd(h1,h2)
    (_,a,b),(_,c,d)=cert['primes']
    primes=(p,a,b,c,d);hs=((p,a,b),(p,c,d));gs=list(map(F,cert['g']))
    G=sum(gs);W=15015;N=2*1414213573**2
    assert 4*10**18<N<401*10**16 and gcd(N,W*prod(primes))==1
    co={():sum((1+F(1,prod(t-1 for t in s)))*g for s,g in zip(hs,gs))}
    for (_,x,y),g in zip(hs,gs):
        co[x,y]=g*(x*y-x-y)
        for t in (x,y):co[p,t]=g*(p*t-t)-p*G
    for x,y in product((a,b),(c,d)):co[p,x,y]=p*G
    assert min(co.values())>=0
    exact=loose=0
    for bits in product((0,1),repeat=len(primes)):
        hit=dict(zip(primes,bits))
        v=sum(-g*(prod(t*hit[t]-1 for t in s)-F(1,prod(t-1 for t in s))) for s,g in zip(hs,gs))
        major=sum(coef*prod(hit[t] for t in term) for term,coef in co.items())
        assert major>=v
        if major==v:exact+=1
        else:loose+=1
    paid=ceil(sum(coef*(cap(prod(term)) if term else M) for term,coef in co.items()))
    assert paid==cert['joint']
    print('N, coprimality, all phase states, tight, strict, recomputed cost',N,gcd(N,prod(primes)*W),exact+loose,exact,loose,paid)
if __name__=='__main__':run()
