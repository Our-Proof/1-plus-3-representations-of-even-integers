"""Independent Möbius/replay for new 8970 branch, 7,11,17,19 excluded."""
from pathlib import Path
from math import prod
from itertools import combinations
import json
A,B=401*10**16,402*10**16
R=Path(__file__).parent;read=lambda n:json.loads((R/n).read_text())
X=read('r08-layer30.json');Q=X['qs'];S=list(map(int,X['single']));P=[list(map(int,r)) for r in X['pair']];gross=int(X['gross']);scale=X['scale']
forced={13,23};excluded={7,11,17,19};W=[q for q in Q if q not in forced|excluded];d0=30*prod(forced)
D=[d0]*(1<<len(W));raw=[0]*len(D);count=[0]*len(D)
L={}
for f in ('r08-lower30.json','r08-lower30-sol-pairs.json','r08-lower30-sol-6630.json','r08-lower30-sol-7410.json','r08-lower30-sol-8970.json'):
    for k,v in read(f).items():L[frozenset(map(int,k.split(',')))]=int(v)
triples=[(frozenset((a,b,c)),int(v)) for a,b,c,v,opts in read('r08-star-scaled40.json')['selected']]
boundary=[(int(g),list(map(int,u))) for a,b,n,g,u in read('r08-boundary-moments40.json')['groups']]
G0=[i for i,q in enumerate(Q) if q not in forced]
fixed=sum(max(0,g-sum(u[i] for i in G0)) for g,u in boundary)
assert fixed==77512456990594043769
mult=lambda d:B//d-(A-1)//d
def population(d,ex):
    return sum((-1)**k*mult(d*prod(t)) for k in range(len(ex)+1) for t in combinations(sorted(ex),k))
for m in range(len(D)):
    if m:
        b=m&-m;D[m]=D[m-b]*W[b.bit_length()-1]
    d=D[m];raw[m]=mult(d);count[m]=population(d,excluded)
for j in range(len(W)):
    b=1<<j
    for k in range(0,len(D),2*b):
        for m in range(k,k+b):count[m]-=count[m+b]
assert min(count)>=0 and sum(count)==population(d0,excluded)
nnec=nreal=0;worst=None;real=None
for m,d in enumerate(D):
    if not raw[m]:continue
    nnec+=1;nreal+=count[m]>0
    F=forced|{q for j,q in enumerate(W) if m>>j&1}
    G=[j for j,q in enumerate(Q) if q not in F]
    high=gross-sum(S[j] for j in G)+sum(P[j][i] for j in G for i in G if i<j)-fixed-sum(v for t,v in triples if not t&F)
    low=max([0]+[v for t,v in L.items() if t<=F])
    net=low-(high+scale-1)//scale-21416854202
    t=(net,sorted(F),count[m]);assert net>0
    if worst is None or t<worst:worst=t
    if count[m] and (real is None or t<real):real=t
print('fixed refund',fixed,'necessary',nnec,'real',nreal,'points',sum(count),'exact forced',count[0],'worst',worst,'real worst',real)
full=population(d0,{7,11});print('full8970',full,'intersection previous two families',full-sum(count),'net new beyond exact forced',sum(count)-count[0])
