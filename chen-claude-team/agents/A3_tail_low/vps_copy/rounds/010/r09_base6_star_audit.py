"""Independent assembly of augmented 5-star + pair-omission refunds + boundary.
Read raw moment tables, verify stored rounding and loss sums, and assemble exact masks.
"""
from pathlib import Path
from math import prod
import json,sys
R=Path(__file__).parent;read=lambda n:json.loads((R/n).read_text())
a=read('r08-boundary-moments40.json');v=read('r08-boundary5.json');old=read('r08-layer30.json');five=read('r08-five-union40.json');lo=read('r08-lower6-sol-more.json')
Q=old['qs'];s=dict(zip(Q,map(int,old['single'])));pair=old['pair'];scale=old['scale'];gross=int(old['gross'])
U5={q:int(x) for q,x in five['pair']}
rows=[]
for (l,h,n,g,U),(l2,h2,n2,m,u5) in zip(a['groups'],v['upper5']):
    assert (l,h,n)==(l2,h2,n2);rows.append((int(g),list(map(int,U)),int(u5)))

# Verify every raw clipping candidate independently. 5 is selected in every cell.
def star(file):
    raw=read(file);assert all(raw[k]==old[k] for k in ('z','T','qs','gross','rows','scale'))
    M={q:int(v) for q,v in raw['single']};loss={q:0 if q==5 else x-s[q] for q,x in M.items()}
    assert loss=={q:int(v) for q,v in raw['loss']} and min(loss.values())>=0
    selected=[]
    for c,q,r,*v in raw['star']:
        F={c,q,r};assert c==5 and len(F)==3 and len(v)==4
        nums=[max(0,int(v[0])-sum(loss[p] for p in F))]
        for m,x in zip((1,2,4),v[1:]):
            delta=sum(-(-m*loss[p]//prod(j-1 for j in F if j!=p)) for p in F)
            nums.append(max(0,int(x)-delta))
        selected.append((c,q,r,max(nums),nums))
    assert selected==[(c,q,r,int(v),list(map(int,nums))) for c,q,r,v,nums in raw['selected']]
    assert len({frozenset(t[:3]) for t in selected})==len(selected)
    assert sum(t[3] for t in selected)==int(raw['debit'])
    print(file,'triangles,nonzero,total',len(selected),sum(t[3]>0 for t in selected),sum(t[3] for t in selected),flush=True)
    return M,selected
M,star0=star('r08-star5-scaled40.json');M2,star1=star('r08-star5-anchor11.json')
assert all(M2[q]==x for q,x in M.items()) and all(11 in t[:3] for t in star1)
assert not {frozenset(t[:3]) for t in star0}&{frozenset(t[:3]) for t in star1}
L5=max(M[5],int(five['single']))
d=read('r08-five-pair-reclaim40.json');assert all(d[k]==old[k] for k in ('z','T','qs','gross','rows','scale'))
reclaim={};records=[]
for q,m,e in d['pair']:
    loss=int(m)-s[q];assert loss>=0
    vals=[max(0,(loss-int(x))//k) for k,x in zip((4,8,16),e)]
    reclaim[q]=max(vals);records.append((q,loss,vals,reclaim[q]))
assert records==[(q,int(loss),list(map(int,vals)),int(v)) for q,loss,vals,v in d['reclaim']]
assert sum(reclaim.values())==int(d['total']);print('pair reclaim',sum(reclaim.values()),flush=True)
A,B=401*10**16,402*10**16

def count(F):
    D=6*prod(F);ex=[5]+[q for q in Q if q not in F]
    def rec(i,m):
        n=B//m-(A-1)//m
        for j in range(i,len(ex)):
            if m*ex[j]>B:break
            n-=rec(j+1,m*ex[j])
        return n
    return rec(0,D)

def calc(F,add_reclaim=False,anchor11=False):
    F=set(F);I=[j for j,q in enumerate(Q) if q not in F]
    rb=sum(max(0,g-u5-sum(u[j] for j in I)) for g,u,u5 in rows)
    raw=gross-sum(s[Q[j]] for j in I)+sum(int(pair[j][i]) for j in I for i in I if i<j)
    r5=L5-sum(U5[Q[j]]-(reclaim.get(Q[j],0) if add_reclaim else 0) for j in I)
    trs=star0+(star1 if anchor11 else [])
    t=sum(x for c,q,r,x,_ in trs if not {c,q,r}&F)
    cap=(raw-r5-t-rb+scale-1)//scale+21416854202
    key=','.join(map(str,sorted(F)))
    net=int(lo[key])-cap
    return net,cap,r5,t,rb

if __name__=='__main__':
    checks=[('7,11,19',False,False),('7,11,23',True,False),('7,13,17',True,False),('7,13,17',True,True),('7,13,19',True,True)]
    counts={}
    for key,re,an in checks:
        F=set(map(int,key.split(',')))
        if key not in counts:counts[key]=count(F)
        res=calc(F,re,an)
        print(key,re,an,'net,cap,extra5,star,boundary',res,'points',counts[key],flush=True)
        assert res[0]>0
    print('distinct population',sum(counts.values()))
