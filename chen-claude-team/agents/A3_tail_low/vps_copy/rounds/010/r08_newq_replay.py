"""Reconcile new true refunds and the disjoint updated boundary for ordinary F={11}."""
from pathlib import Path
from itertools import combinations
import json
R=Path(__file__).resolve().parent
p=json.loads((R/'r08-layer30.json').read_text());Q=p['qs'];G=int(p['gross']);S=list(map(int,p['single']));P=[list(map(int,r)) for r in p['pair']];assert int(p['empty'])==G-sum(S)+sum(map(sum,P))
s=json.loads((R/'r08-star-scaled40.json').read_text());assert s['qs']==Q and int(s['gross'])==G
q=json.loads((R/'r08-newq-refund40.json').read_text());assert q['forced']==[11] and q['newQ']==[97,101] and int(q['gross'])==G and q['rows']==p['rows']
Pq=list(map(int,q['plain']));Sq=list(map(int,q['strong']));cross=int(q['cross'])
for v,key in [(Pq,'overlap'),(Sq,'overlapStrong')]:
    assert max(v[:2])<=v[2]<=sum(v[:2]) and 0<=sum(v[:2])-v[2]<=cross
    assert sum(v[:2])-v[2]==int(q[key])
assert all(a<=b for a,b in zip(Pq,Sq))
F={11};I=[i for i,q in enumerate(Q) if q not in F]
old=G-sum(S[i] for i in I)+sum(P[j][i] for i,j in combinations(I,2))
star=sum(int(v) for a,b,c,v,_ in s['selected'] if not F.intersection((a,b,c)))
b=json.loads((R/'r08-boundary-moments40.json').read_text());bnew=json.loads((R/'r08-boundary-newq40.json').read_text());bm=json.loads((R/'r08-boundary-newq-moments40.json').read_text());assert [97,101]==bnew['newQ']==bm['qs'];assert G==int(b['raw'])==int(bnew['raw'])==int(bm['raw'])
rows=[]
for (lo,hi,n,g,U),(lo2,hi2,n2,caps),(lo3,hi3,n3,g3,V) in zip(b['groups'],bnew['rows'],bm['groups']):
    assert (lo,hi,n)==(lo2,hi2,n2)==(lo3,hi3,n3) and g==g3
    rows.append((int(g),[int(x) for x in U],[min(int(c[1]),int(v)) for c,v in zip(caps,V)]))
assert len(rows)==len(b['groups'])==len(bnew['rows'])==len(bm['groups'])==350
L=6445134954138825;four=21416854202
ans=[]
for J,k in [((),None),((0,),0),((1,),1),((0,1),2)]:
    D=sum(max(0,g-sum(U[i] for i in I)-sum(V[j] for j in J)) for g,U,V in rows)
    Rq=0 if k is None else Sq[k]
    cap=(old-star-D-Rq+999999)//1000000+four
    label=','.join(str(q['newQ'][j]) for j in J) or 'none'
    ans.append((label,D,Rq,cap,L-cap))
print('old polynomial numerator',old,'old star numerator',star)
for t in ans:print(*t,'improvement',t[-1]-ans[0][-1])
