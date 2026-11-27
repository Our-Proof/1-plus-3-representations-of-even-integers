"""Independent Möbius count and direct complement polynomial for 6630 family."""
from pathlib import Path
from math import prod
import json,sys
A,B=401*10**16,402*10**16
R=Path(__file__).parent
read=lambda n:json.loads((R/n).read_text())
X=read('r08-layer30.json');Q=X['qs'];S=list(map(int,X['single']));P=[list(map(int,row)) for row in X['pair']];gross=int(X['gross']);scale=X['scale']
other='--7410' in sys.argv
forced={13,19} if other else {13,17};excluded={7,11};W=[q for q in Q if q not in forced|excluded];d0=30*prod(forced)
D=[d0]*(1<<len(W));raw=[0]*len(D);count=[0]*len(D)
L={}
for f in ('r08-lower30.json','r08-lower30-add.json','r08-lower30-17.json','r08-lower30-last.json','r09-lower30-pairs.json','r08-lower30-complement.json','r08-lower30-sol-pairs.json','r08-lower30-sol-6630.json'):
    for k,v in read(f).items():L[frozenset(map(int,k.split(',')))]=int(v)
if other:
    for k,v in read('r08-lower30-sol-7410.json').items():L[frozenset(map(int,k.split(',')))]=int(v)
    triples=[(frozenset((q,r,t)),int(v)) for q,r,t,v in read('r08-star-refund40.json')['selected']]
else:triples=[]

def mult(d):return B//d-(A-1)//d
for m in range(len(D)):
    if m:
        b=m&-m;D[m]=D[m-b]*W[b.bit_length()-1]
    d=D[m];raw[m]=mult(d);count[m]=raw[m]-mult(7*d)-mult(11*d)+mult(77*d)
for j in range(len(W)):
    b=1<<j
    for k in range(0,len(D),b*2):
        for m in range(k,k+b):count[m]-=count[m+b]
assert min(count)>=0
assert sum(count)==mult(d0)-mult(7*d0)-mult(11*d0)+mult(77*d0)
nnec=nreal=0;worst=None;worst_real=None
for m,d in enumerate(D):
    if not raw[m]:continue
    nnec+=1;nreal+=count[m]>0
    F=forced|{q for j,q in enumerate(W) if m>>j&1}
    G=[j for j,q in enumerate(Q) if q not in F]
    high=gross-sum(S[j] for j in G)+sum(P[j][i] for j in G for i in G if i<j)
    high-=sum(v for tr,v in triples if not tr&F)
    low=max([0]+[v for k,v in L.items() if k<=F])
    net=low-(high+scale-1)//scale-21416854202
    item=(net,sorted(F),count[m])
    if worst is None or item<worst:worst=item
    if count[m] and (worst_real is None or item<worst_real):worst_real=item
    assert net>0
print('necessary',nnec,'real',nreal,'points',sum(count),'exact forced',count[0],'worst',worst,'worst real',worst_real)

if other:
    pop=lambda d:mult(d)-mult(7*d)-mult(11*d)+mult(77*d)
    inter=pop(30*13*17*19)
    print('intersection of 6630/7410, union',inter,pop(6630)+pop(7410)-inter)
