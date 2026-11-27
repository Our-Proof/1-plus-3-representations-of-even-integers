"""Integer/rational checks for density in dyadic windows and arbitrary bridge segments."""
from fractions import Fraction as F
from math import gcd, isqrt, prod
from pathlib import Path
import json

K=1800000011
U=142*10**18-137
G=1854
B=G*K+1
W=(B-1)//2

def exp_bounds(x, n):
    term=total=F(1)
    for k in range(1,n+1):
        term=term*x/k
        total+=term
    return total,total+term*x/(n+1)/(1-x/(n+2))

def main():
    assert all(K%k for k in range(2,isqrt(K)+1))
    table=json.loads((Path(__file__).resolve().parents[1]/'008/r03-two-scale.json').read_text())
    proved=set()
    for p in sorted(map(int,table)):
        if p==2:assert table[str(p)]==[]
        else:
            a,fac=table[str(p)]
            assert all(q in proved for q,_ in fac) and prod(q**e for q,e in fac)==p-1
            assert pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,_ in fac)
        proved.add(p)
    assert U in proved
    assert exp_bounds(F(2884,100),120)[0]>B
    assert 2*exp_bounds(F(67),220)[1] < K*U
    primes=bytearray([1])*20002
    primes[:2]=bytes(2)
    for p in range(2,isqrt(len(primes)-1)+1):
        if primes[p]:primes[p*p::p]=bytes((len(primes)-1-p*p)//p+1)
    hits=0
    for n in range(1,10001):
        hits+=primes[2*n+1]
        assert 279*hits>=20*n
    n=10000
    assert (2*n+1)/F('27.84')-1>F(20,279)*n
    assert 2/F('27.84')>F(20,279)
    assert 280*W < 10**18-1 and F(20,279)*(1-F(1,280))==F(1,14)
    assert F(195,100)*(isqrt(B)+1)+1<124000*F('28.84')
    threshold=F(124000)/(2/F('28.84')-F(1,15))
    assert threshold<46243449
    print('max odd residual',B,'max block length',W,'KU',K*U,'first valid local threshold',threshold.__ceil__())
if __name__=='__main__':main()
