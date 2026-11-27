"""Boundary survivors for the simultaneous mod-3/mod-5 allowed condition."""
from pathlib import Path
from math import isqrt
from bisect import bisect_right
import json
R=Path(__file__).resolve().parent
v=json.loads((R/'r08-boundary-moments40.json').read_text());M=max(hi for lo,hi,n,g,U in v['groups'])
s=bytearray(b'\1')*(M+1);s[:2]=b'\0\0'
for p in range(2,isqrt(M)+1):
    if s[p]:s[p*p::p]=b'\0'*((M-p*p)//p+1)
ps=[p for p in range(v['z']+1,M+1) if s[p]];Q=[q for q in v['qs'] if q>=31];out=[];total=0;total2=0
for lo,hi,n,g,U in v['groups']:
    a=ps[bisect_right(ps,lo):bisect_right(ps,hi)];assert len(a)==n
    f=[[0]*5 for _ in range(3)]
    for p in a:f[p%3][p%5]+=1
    m=min(sum(f[r])-f[r][c] for r in (1,2) for c in (1,2,3,4))
    G=int(g);L=G*m//n;caps=[]
    for q in Q:
        h=[[[0]*5 for _ in range(3)] for _ in range(q)]
        for p in a:h[p%q][p%3][p%5]+=1
        z=max(sum(h[t][r])-h[t][r][c] for t in range(1,q) for r in (1,2) for c in (1,2,3,4))
        up=min(int(U[v['qs'].index(q)]),(G*z+n-1)//n)
        caps.append([q,z,str(up)])
    D=max(0,L-sum(int(U[v['qs'].index(q)]) for q in Q));D2=max(0,L-sum(int(u) for q,z,u in caps));total+=D;total2+=D2
    out.append([lo,hi,n,m,str(L),caps])
print(total,total2)
(R/'r08-boundary15.json').write_text(json.dumps({'scale':v['scale'],'raw':v['raw'],'bad':v['bad'],'Q':Q,'rows':out,'refund':str(total),'refund2':str(total2)},separators=(',',':'))+'\n')
