"""Rebuild true fine-bin mod-15 unit patterns and joint mod-q conditional bounds."""
from pathlib import Path
from math import isqrt,prod
import json
R=Path(__file__).parent;read=lambda n:json.loads((R/n).read_text())
a=read('r08-boundary-moments40.json');b=read('r08-boundary15.json');layer=read('r08-both-allowed-layers40.json');L=read('r08-lower2-sol.json')
assert all(a[k]==b[k] for k in ('scale','raw','bad'))
M=max(h for l,h,n,g,u in a['groups']);N=(M+1)//2
odd=bytearray(b'\1')*N;odd[0]=0
for p in range(3,isqrt(M)+1,2):
    if odd[p//2]:
        i=p*p//2;odd[i::p]=bytes((N-1-i)//p+1)
Q=b['Q'];assert Q==layer['qs'];refund=refund0=0
for (lo,hi,n,g,U),(l2,h2,n2,m,lower,caps) in zip(a['groups'],b['rows']):
    assert (lo,hi,n)==(l2,h2,n2)
    pp=[p for p in range(lo+1+lo%2,hi+1,2) if odd[p//2]]
    assert len(pp)==n
    # Directly enumerate the eight allowed CRT A patterns independently.
    patterns=[{r0 for r0 in (1,2,4,7,8,11,13,14) if r0%3==r and r0%5!=c} for r in (1,2) for c in (1,2,3,4)]
    assert all(len(t)==3 for t in patterns)
    hist=[0]*15
    for p in pp:hist[p%15]+=1
    mn=min(sum(hist[r] for r in pat) for pat in patterns)
    g=int(g);ll=g*mn//n
    assert m==mn and int(lower)==ll
    zcaps=[]
    for q,z0,up0 in caps:
        hist=[[0]*15 for _ in range(q)]
        for p in pp:hist[p%q][p%15]+=1
        z=max(sum(hist[t][r] for r in pat) for t in range(1,q) for pat in patterns)
        up=min(int(U[a['qs'].index(q)]),(g*z+n-1)//n)
        assert z==z0 and up==int(up0)
        zcaps.append(up)
    refund+=max(0,ll-sum(zcaps))
    refund0+=max(0,ll-sum(int(U[a['qs'].index(q)]) for q in Q))
assert refund==int(b['refund2']) and refund0==int(b['refund'])
raw=int(layer['gross'])-sum(map(int,layer['single']))+sum(int(x) for row in layer['pair'] for x in row)
assert raw==int(layer['empty'])
cap=(raw-refund+layer['scale']-1)//layer['scale']+21416854202
F={7,11,13,17,19,23,29};key=','.join(map(str,sorted(F)));net=int(L[key])-cap
D=2*prod(F);assert D==431312882
ex=[3,5]+Q;A,B=401*10**16,402*10**16
def count(i,m):
    n=B//m-(A-1)//m
    for j in range(i,len(ex)):
        if m*ex[j]>B:break
        n-=count(j+1,m*ex[j])
    return n
print('fine bins',len(a['groups']),'refund',refund,'old unconditioned refund',refund0,'cap',cap,'net',net,'population',count(0,D))
