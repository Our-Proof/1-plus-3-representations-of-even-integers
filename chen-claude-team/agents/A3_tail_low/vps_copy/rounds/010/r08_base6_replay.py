"""Exact mode 6 certificate with 5 forbidden, old quadratic and boundary, optional 5-star."""
from pathlib import Path
from itertools import combinations
from math import prod
import json,sys
R=Path(__file__).resolve().parent
p=json.loads((R/'r08-layer30.json').read_text());Q=p['qs'];S=list(map(int,p['single']));P=[list(map(int,row)) for row in p['pair']];G=int(p['gross']);assert int(p['empty'])==G-sum(S)+sum(map(sum,P))
f=json.loads((R/'r08-five-union40.json').read_text());assert f['qs']==Q and int(f['gross'])==G
b=json.loads((R/'r08-boundary-moments40.json').read_text());b5=json.loads((R/'r08-boundary5.json').read_text());assert b['qs']==Q and int(b['raw'])==G==int(b5['raw'])
assert len(b['groups'])==len(b5['upper5'])
for (lo,hi,n,g,U),(lo5,hi5,n5,m,U5) in zip(b['groups'],b5['upper5']):assert (lo,hi,n)==(lo5,hi5,n5) and int(U5)==(int(g)*m+n-1)//n
L={}
for name in ['r08-lower6-sol.json','r08-lower6-sol-more.json']:
    L.update({frozenset(int(q) for q in k.split(',') if q):int(v) for k,v in json.loads((R/name).read_text()).items()})
star=[];L5=int(f['single'])
if '--star5' in sys.argv:
    s=json.loads((R/'r08-star5-scaled40.json').read_text());assert s['qs']==Q and int(s['gross'])==G
    M={q:int(v) for q,v in s['single']};loss={q:(0 if q==5 else v-S[Q.index(q)]) for q,v in M.items()};assert min(loss.values())>=0
    L5=max(L5,M[5])
    for a,b_,c,*whole in s['star']:
        T={a,b_,c};vals=[]
        for k,w in enumerate(map(int,whole)):
            if k==0:delta=sum(loss[q] for q in T)
            else:
                m=1<<(k-1);delta=sum((m*loss[q]+prod(r-1 for r in T-{q})-1)//prod(r-1 for r in T-{q}) for q in T)
            vals.append(max(0,w-delta))
        star.append([a,b_,c,max(vals)])
    assert star==[[a,b_,c,int(v)] for a,b_,c,v,_ in s['selected']]
    if '--anchor11' in sys.argv:
        a11=json.loads((R/'r08-star5-anchor11.json').read_text());assert a11['qs']==Q and int(a11['gross'])==G
        M11={q:int(v) for q,v in a11['single']};assert all(M11[q]==v for q,v in M.items())
        loss11={q:(0 if q==5 else v-S[Q.index(q)]) for q,v in M11.items()};assert min(loss11.values())>=0
        extra=[]
        for a,b_,c,*whole in a11['star']:
            T={a,b_,c};assert 11 in T;vals=[]
            for k,w in enumerate(map(int,whole)):
                if k==0:delta=sum(loss11[q] for q in T)
                else:
                    m=1<<(k-1);delta=sum((m*loss11[q]+prod(r-1 for r in T-{q})-1)//prod(r-1 for r in T-{q}) for q in T)
                vals.append(max(0,w-delta))
            extra.append([a,b_,c,max(vals)])
        assert extra==[[a,b_,c,int(v)] for a,b_,c,v,_ in a11['selected']]
        assert not {frozenset(v[:3]) for v in star}&{frozenset(v[:3]) for v in extra}
        star+=extra
reclaim={}
if '--reclaim5' in sys.argv:
    assert '--star5' in sys.argv
    d=json.loads((R/'r08-five-pair-reclaim40.json').read_text());assert d['qs']==Q and int(d['gross'])==G
    rows=[]
    for q,M,E in d['pair']:
        delta=int(M)-S[Q.index(q)];assert delta>=0
        vals=[max(0,(delta-int(e))//(4<<j)) for j,e in enumerate(E)]
        reclaim[q]=max(vals);rows.append([q,str(delta),list(map(str,vals)),str(reclaim[q])])
    assert rows==d['reclaim'] and sum(reclaim.values())==int(d['total'])
for key in [x for x in sys.argv[1:] if not x.startswith('--')] or ['7,11,13','7,11,17']:
    F={int(q) for q in key.split(',') if q};I=[i for i,q in enumerate(Q) if q not in F]
    upper=G-sum(S[i] for i in I)+sum(P[j][i] for i,j in combinations(I,2))
    R5=L5-sum(int(v)-reclaim.get(q,0) for q,v in f['pair'] if q not in F)
    # In ordinary true-union mode refund at least max(0,R5).
    # In augmented-polygon mode keep the signed value, even if negative.
    if not star:R5=max(0,R5)
    D=sum(max(0,int(g)-int(U5)-sum(int(U[i]) for i in I)) for (lo,hi,n,g,U),(_,_,_,_,U5) in zip(b['groups'],b5['upper5']))
    T=sum(v for a,b_,c,v in star if not F.intersection((a,b_,c)))
    cap=(upper-R5-T-D+999999)//1000000+21_416_854_202
    l=max(v for k,v in L.items() if k<=F)
    print(key or 'empty',l,upper,R5,T,D,cap,l-cap)
