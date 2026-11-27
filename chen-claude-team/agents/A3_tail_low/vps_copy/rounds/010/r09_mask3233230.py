"""Independent Möbius and full complement-pair replay for base-10 family."""
from pathlib import Path
from math import prod
import json
A,B=401*10**16,402*10**16
R=Path(__file__).parent;read=lambda n:json.loads((R/n).read_text())
X=read('r08-layer30.json');Q=X['qs'];S=list(map(int,X['single']));P=[list(map(int,r)) for r in X['pair']];gross=int(X['gross']);scale=X['scale']
three=read('r08-three-union40.json');U3={q:int(v) for q,v in three['pair']}
a=read('r08-boundary-moments40.json');v=read('r08-boundary3.json')
forced={7,11,13,17,19};W=[q for q in Q if q not in forced];d0=10*prod(forced)
assert d0==3233230
L={}
for file in ('r08-lower10-sol.json','r08-lower10-sol-3233230.json'):
    for k,v_ in read(file).items():L[frozenset(map(int,k.split(',')))]=int(v_)
G0=[i for i,q in enumerate(Q) if q not in forced]
fixed=sum(max(0,int(g)-int(u3)-sum(int(U[j]) for j in G0)) for (l,h,n,g,U),(l2,h2,n2,m,u3) in zip(a['groups'],v['upper3']))
assert fixed==23899697288883435443
D=[d0]*(1<<len(W));raw=[0]*len(D);count=[0]*len(D)
mult=lambda d:B//d-(A-1)//d
for m in range(len(D)):
    if m:
        b=m&-m;D[m]=D[m-b]*W[b.bit_length()-1]
    d=D[m];raw[m]=mult(d);count[m]=raw[m]-mult(3*d)
for j in range(len(W)):
    b=1<<j
    for k in range(0,len(D),2*b):
        for m in range(k,k+b):count[m]-=count[m+b]
assert min(count)>=0 and sum(count)==mult(d0)-mult(3*d0)
nnec=nreal=0;worst=None;worstreal=None
for m,d in enumerate(D):
    if not raw[m]:continue
    nnec+=1;nreal+=count[m]>0
    F=forced|{q for j,q in enumerate(W) if m>>j&1}
    G=[j for j,q in enumerate(Q) if q not in F]
    d3=max(0,int(three['single'])-sum(U3[Q[j]] for j in G))
    high=gross-sum(S[j] for j in G)+sum(P[j][i] for j in G for i in G if i<j)-d3-fixed
    low=max(v for t,v in L.items() if t<=F)
    net=low-(high+scale-1)//scale-21416854202;assert net>0
    row=(net,sorted(F),count[m])
    if worst is None or row<worst:worst=row
    if count[m] and (worstreal is None or row<worstreal):worstreal=row
print('necessary',nnec,'real',nreal,'points',sum(count),'worst',worst,'real worst',worstreal)
old=count[0]+count[1<<W.index(23)]
print('prior exact',old,'net addition',sum(count)-old)
