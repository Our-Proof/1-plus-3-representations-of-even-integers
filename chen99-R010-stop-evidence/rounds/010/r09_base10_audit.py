"""Independent mod-3 boundary prime counts and exact base-10 populations."""
from pathlib import Path
from math import isqrt,prod
import json
R=Path(__file__).parent;read=lambda n:json.loads((R/n).read_text())
a=read('r08-boundary-moments40.json');v=read('r08-boundary3.json');old=read('r08-layer30.json');three=read('r08-three-union40.json');low=read('r08-lower10-sol.json')
assert all(a[k]==v[k] for k in ('scale','raw','bad'))
assert all(old[k]==three[k] for k in ('scale','gross','rows','qs','z','T'))
M=max(h for l,h,n,g,u in a['groups']);N=(M+1)//2
odd=bytearray(b'\1')*N;odd[0]=0
for p in range(3,isqrt(M)+1,2):
    if odd[p//2]:
        i=p*p//2;odd[i::p]=bytes((N-1-i)//p+1)
rows=[]
for (l,h,n,g,U),(l2,h2,n2,m,u3) in zip(a['groups'],v['upper3']):
    assert (l,h,n)==(l2,h2,n2)
    c=[0]*3
    for x in range(l+1+l%2,h+1,2):
        if odd[x//2]:c[x%3]+=1
    assert not c[0] and sum(c)==n and max(c)==m
    g=int(g);x=(g*m+n-1)//n;assert x==int(u3)
    rows.append((g,list(map(int,U)),x))
Q=old['qs'];S=list(map(int,old['single']));P=old['pair'];G=int(old['gross']);scale=old['scale']
U3={q:int(v) for q,v in three['pair']}
A,B=401*10**16,402*10**16
for key in ['7,11,13,17,19','7,11,13,17,19,23']:
    F=set(map(int,key.split(',')));I=[j for j,q in enumerate(Q) if q not in F]
    raw=G-sum(S[j] for j in I)+sum(int(P[j][i]) for j in I for i in I if i<j)
    d3=max(0,int(three['single'])-sum(U3[Q[j]] for j in I))
    rb=sum(max(0,g-u3-sum(u[j] for j in I)) for g,u,u3 in rows)
    cap=(raw-d3-rb+scale-1)//scale+21416854202
    net=int(low[key])-cap
    D=10*prod(F);ex=[3]+[q for q in Q if q not in F]
    def count(i,m):
        n=B//m-(A-1)//m
        for j in range(i,len(ex)):
            if m*ex[j]>B:break
            n-=count(j+1,m*ex[j])
        return n
    print(key,'D3',d3,'boundary3',rb,'cap',cap,'net',net,'population',count(0,D),flush=True)
