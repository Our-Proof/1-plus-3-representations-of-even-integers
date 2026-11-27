"""Independent gamma check by the diagonal gcd form and exclusion of missing primes."""
from bisect import bisect_left,bisect_right
from pathlib import Path
from math import gcd
from functools import cache
from csv import DictReader
from sys import argv
from r02_band import DS,UNIT,K,divs,primes,ceildiv
T=10**45
IDS={d:i for i,(d,*_) in enumerate(DS)}
PHS=[row[2] for row in DS]
DATA=[(d,l*T//(d*K),ceildiv(l*T,d*K),[IDS[t] for t in divs(d)]) for d,l,_,_,_ in DS]
@cache
def quadratic(s):
    lows=[0]*len(DS);highs=lows.copy()
    for d,x,y,ds in DATA:
        if gcd(d,s)==1:
            for idx in ds:
                lows[idx]+=x
                highs[idx]+=y
    ll=hh=0
    for x,y,phi in zip(lows,highs,PHS):
        a=x*x
        b=y*y
        ll+=phi*(0 if x<=0<=y else min(a,b))
        hh+=phi*max(a,b)
    return ll,hh
def check(path,stride=1):
    start,end=map(int,Path(path).stem.split('_')[-2:])
    supp=set()
    ds=sorted(IDS)
    for d in ds:
        for e in ds[bisect_left(ds,max(d,ceildiv(start,d))):bisect_right(ds,end//d)]:
            if gcd(d,e)==1:supp.add(d*e)
    with open(path) as f:
        rows=list(DictReader(f,delimiter='\t'))
    assert {int(r['h']) for r in rows}==supp
    cnt=0
    for i,row in enumerate(rows):
        if i%stride and i+1<len(rows):continue
        h=int(row['h']);l=u=0
        for t in divs(h):
            a,b=quadratic(t)
            if len(primes(t))%2:
                l-=b;u-=a
            else:l+=a;u+=b
        assert int(row['gamma_lower_e24'])*T*T<=l*UNIT,(h, row['gamma_lower_e24'],l*UNIT//(T*T),u*UNIT//(T*T))
        assert int(row['gamma_upper_e24'])*T*T>=u*UNIT,(h,row['gamma_upper_e24'],l*UNIT//(T*T),u*UNIT//(T*T))
        cnt+=1
    print('support size, diagonal-form checks:',len(supp),cnt,flush=True)
if __name__=='__main__':
    for p in argv[2:]:check(p,int(argv[1]))
