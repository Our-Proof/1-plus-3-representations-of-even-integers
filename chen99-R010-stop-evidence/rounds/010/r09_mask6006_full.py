"""Independent Möbius population and 5-star polynomial audit for all 6006 multiples missing 5."""
from r09_base6_star_audit import read,Q,s,pair,scale,gross,U5,rows,L5,reclaim,star0,count,A,B
from math import prod
forced={7,11,13};F0=6*prod(forced);V=[q for q in Q if q not in forced]
D=[F0]*(1<<len(V));raw=[0]*len(D);n=[0]*len(D)
L={}
for f in ('r08-lower6-sol.json','r08-lower6-sol-more.json','r08-lower6-sol-6006.json'):
    for k,v in read(f).items():L[frozenset(map(int,k.split(','))) if k else frozenset()]=int(v)
mult=lambda d:B//d-(A-1)//d
for m in range(len(D)):
    if m:
        bit=m&-m;D[m]=D[m-bit]*V[bit.bit_length()-1]
    d=D[m];raw[m]=mult(d);n[m]=raw[m]-mult(5*d)
for j in range(len(V)):
    bit=1<<j
    for k in range(0,len(D),2*bit):
        for m in range(k,k+bit):n[m]-=n[m+bit]
assert min(n)>=0 and sum(n)==mult(F0)-mult(5*F0)
I0=[j for j,q in enumerate(Q) if q not in forced]
rb=sum(max(0,a-u5-sum(u[j] for j in I0)) for a,u,u5 in rows)
assert rb==59798555427435985593
num=real=0;worst=None;worstreal=None
for m,d in enumerate(D):
    if not raw[m]:continue
    num+=1;real+=n[m]>0
    F=forced|{q for j,q in enumerate(V) if m>>j&1}
    J=[j for j,q in enumerate(Q) if q not in F]
    base=gross-sum(s[Q[j]] for j in J)+sum(int(pair[j][i]) for j in J for i in J if i<j)
    five=L5-sum(U5[Q[j]]-reclaim.get(Q[j],0) for j in J)
    star=sum(x for a,b,c,x,_ in star0 if not {a,b,c}&F)
    cap=(base-five-star-rb+scale-1)//scale+21416854202
    low=max(v for f,v in L.items() if f<=F)
    net=low-cap;assert net>0
    elem=(net,sorted(F),n[m])
    if worst is None or elem<worst:worst=elem
    if n[m] and (worstreal is None or elem<worstreal):worstreal=elem
print('necessary',num,'real',real,'total points',sum(n),'exact forced',n[0],'worst',worst,'real worst',worstreal)
old=n[0]+sum(n[1<<V.index(q)] for q in (17,19,23))
print('previous 4 exact masks',old,'net newly certified',sum(n)-old)
