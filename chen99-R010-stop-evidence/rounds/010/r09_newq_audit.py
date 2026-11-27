"""Independent numerical/logic audit for the two new q refunds on exact F={11}."""
from pathlib import Path
from math import isqrt
from itertools import combinations
import json
R=Path(__file__).parent;read=lambda n:json.loads((R/n).read_text())
old=read('r08-layer30.json');star=read('r08-star-scaled40.json');q=read('r08-newq-refund40.json');b=read('r08-boundary-moments40.json');v=read('r08-boundary-newq40.json');bm=read('r08-boundary-newq-moments40.json')
Q=old['qs'];F={11};G=int(old['gross']);S=list(map(int,old['single']));P=old['pair'];scale=old['scale'];I=[j for j,t in enumerate(Q) if t not in F]
assert q['old']==[Q[i] for i in I] and q['forced']==[11] and q['anchor']==7 and q['newQ']==[97,101]
assert int(q['gross'])==G==int(b['raw'])==int(v['raw'])==int(bm['raw']) and q['rows']==old['rows']
# Pointwise anchor inequality for all possible event populations.
for flag in (0,1):
    for k in range(len(I)):
        pol=(1-flag)*(1-k)
        assert pol<=int(flag==0 and k==0)
plain=list(map(int,q['plain']));strong=list(map(int,q['strong']));cross=int(q['cross'])
for k,row in enumerate(q['detail']):
    assert [r for r,_ in row['pairs']]==q['old'] and [r for r,_ in row['triples']]==[r for r in q['old'] if r!=7]
    a=int(row['single'])-sum(int(v) for _,v in row['pairs']);d=a+sum(int(v) for _,v in row['triples'])
    # Sum of positive parts >= positive part of the sum; aggregate moments
    # cannot reproduce the per-cell positive parts, so don't assert equality.
    assert plain[k]>=max(0,a) and strong[k]>=max(0,d) and strong[k]>=plain[k]
for vec,key in ((plain,'overlap'),(strong,'overlapStrong')):
    assert max(vec[:2])<=vec[2]<=sum(vec[:2])
    fee=sum(vec[:2])-vec[2]
    assert 0<=fee<=cross and fee==int(q[key])
# Independent true odd-prime reconstruction of the simpler per-a maxima.
M=max(h for l,h,n,g,u in b['groups']);N=(M+1)//2
odd=bytearray(b'\1')*N;odd[0]=0
for p in range(3,isqrt(M)+1,2):
    if odd[p//2]:
        j=p*p//2;odd[j::p]=bytes((N-1-j)//p+1)
rows=[]
for (l,h,n,g,U),(l2,h2,n2,caps),(l3,h3,n3,g3,V) in zip(b['groups'],v['rows'],bm['groups']):
    assert (l,h,n)==(l2,h2,n2)==(l3,h3,n3) and g==g3
    pp=[p for p in range(l+1+l%2,h+1,2) if odd[p//2]];assert len(pp)==n
    actual=[];g=int(g)
    for t,(m,upper),v_ in zip(q['newQ'],caps,V):
        hist=[0]*t
        for p in pp:hist[p%t]+=1
        assert hist[0]==0 and max(hist)==m
        uy=(g*m+n-1)//n;assert uy==int(upper)
        actual.append(min(uy,int(v_)))
    rows.append((g,list(map(int,U)),actual))
assert len(rows)==350==len(v['rows'])==len(bm['groups'])
raw=G-sum(S[i] for i in I)+sum(int(P[j][i]) for j in I for i in I if i<j)
star_ref=sum(int(v) for a,b_,c,v,opts in star['selected'] if not {a,b_,c}&F)
low=6445134954138825;four=21416854202;base=None
for J,k in [((),None),((0,),0),((1,),1),((0,1),2)]:
    rb=sum(max(0,g-sum(u[i] for i in I)-sum(v[j] for j in J)) for g,u,v in rows)
    r=0 if k is None else strong[k]
    cap=(raw-star_ref-rb-r+scale-1)//scale+four;net=low-cap
    if base is None:base=net
    print('active',J,'boundary',rb,'new refund',r,'net',net,'improvement',net-base)
    assert net<0
