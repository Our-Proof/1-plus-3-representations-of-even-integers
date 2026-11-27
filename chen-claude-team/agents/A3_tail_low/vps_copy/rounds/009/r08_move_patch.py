"""Generate or verify short Goldbach exceptions for newly feasible masks."""
from collections import Counter
from functools import lru_cache
from math import gcd,isqrt
from pathlib import Path
import json,random,sys
from r08_move import new_masks

def probable(n):
    if n<2:return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%q==0:return n==q
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        if a%n==0:continue
        v=pow(a,d,n)
        if v in (1,n-1):continue
        for i in range(1,s):
            v=v*v%n
            if v==n-1:break
        else:return False
    return True

@lru_cache(None)
def split(n):
    if n==1:return ()
    if probable(n):return (n,)
    for f in range(2,1000):
        if n%f==0:return split(f)+split(n//f)
    rng=random.Random(n)
    while True:
        c=rng.randrange(1,n); x=y=rng.randrange(1,n)
        d=1
        while d==1:
            x=(x*x+c)%n
            y=(y*y+c)%n;y=(y*y+c)%n
            d=gcd(x-y,n)
        if d<n:return split(d)+split(n//d)

def generate(end):
    nodes={}
    def prove(p):
        if p in nodes:return
        if p==2:nodes[p]={};return
        factors=sorted(Counter(split(p-1)).items())
        for q,e in factors:prove(q)
        a=2
        while not (pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,e in factors)):
            a+=1
        nodes[p]={'g':a,'factors':factors}
    pairs=[]
    for n in new_masks(end):
        for q in range(3,100000,2):
            if probable(q) and probable(n-q):
                prove(q);prove(n-q);pairs.append([n,q]);break
        else:raise RuntimeError(n)
    return dict(end=end,pairs=pairs,lucas=nodes)

def verify(data):
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'001'))
    from r08_verify import certify_primes
    proven=certify_primes(data['lucas'])
    assert [n for n,q in data['pairs']]==new_masks(data['end'])
    for n,q in data['pairs']:assert q in proven and n-q in proven
    print('verified sparse targets, Lucas nodes, right endpoint',
          len(data['pairs']),len(proven),data['end'])

if __name__=='__main__':
    if sys.argv[1]=='--build':
        print(json.dumps(generate(int(sys.argv[2])),separators=(',',':')))
    else: verify(json.loads(Path(sys.argv[1]).read_text()))
