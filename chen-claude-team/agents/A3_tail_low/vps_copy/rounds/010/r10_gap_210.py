"""Independent smallest-divisor-pair count, and last prime certificate."""
from functools import lru_cache
from itertools import product
from math import gcd, prod
from pathlib import Path
import json

L=10**20; A=142*10**18; P=A-137
Q=(11,13,17,19,23,29,31,37,41,43,47)
D=(11**3,11**2*13)
T0,T1=L//210,A//210
R=tuple(tuple(d*pow(210,-1,p)%p for p in Q) for d in D)

@lru_cache(None)
def inv(m,p):return pow(m,-1,p)

def add(a,m,b,p):return a+m*((b-a)*inv(m,p)%p),m*p

def count_pair(i,j):
    need={i:R[0][i]}
    if j in need and need[j]!=R[1][j]:return 0
    need[j]=R[1][j]
    banned=[set() for _ in Q]
    for k in range(i):banned[k].add(R[0][k])
    for k in range(j):banned[k].add(R[1][k])
    if any(b in banned[k] for k,b in need.items()):return 0
    a,m=0,1
    for k,b in sorted(need.items()):a,m=add(a,m,b,Q[k])
    forbidden=[(Q[k],tuple(sorted(bs))) for k,bs in enumerate(banned) if bs and k not in need]
    def visit(k,a,m):
        if k==len(forbidden):return (T1-a)//m-(T0-a)//m
        p,bs=forbidden[k]
        return visit(k+1,a,m)-sum(visit(k+1,*add(a,m,b,p)) for b in bs)
    val=visit(0,a,m);assert val>=0;return val


def certificate():
    path=Path(__file__).resolve().parents[1]/'008/r03-two-scale.json'
    data=json.loads(path.read_text());done={2}
    def prime(n):
        if n in done:return
        a,f=data[str(n)];assert n>2 and 1<a<n
        assert len(f)==len({r for r,e in f}) and all(e>0 for r,e in f)
        for r,e in f:assert r<n;prime(r)
        assert prod(r**e for r,e in f)==n-1
        assert pow(a,n-1,n)==1
        assert all(gcd(n,pow(a,(n-1)//r,n)-1)==1 for r,e in f)
        done.add(n)
    prime(P)
    return len(done)

if __name__=='__main__':
    # With prime factors >=11, >=4 factors exceed the residual limit;
    # for triples the first three products in sorted order start 1331,1573,1859.
    assert 11**4>1855 and 11*13**2>1855 and 11**2*17>1855
    vals=[count_pair(i,j) for i,j in product(range(len(Q)),repeat=2)]
    total=sum(vals)
    nlo=(T0+1)*210;nhi=T1*210
    assert 0<nhi-P==37 and nlo<L+210 and nhi>A-210
    print('last prime certificate nodes',certificate())
    print('first last 210-multiple',nlo,nhi,'last residual',nhi-P)
    print('nonzero pairs',sum(x>0 for x in vals),'certified',total)
    print('2310 multiples',A//2310-L//2310,'extra',total-(A//2310-L//2310))
