"""Add q=97,101 to invalid-boundary survivor refunds, using exact a maxima."""
from pathlib import Path
from itertools import combinations
from math import isqrt
from bisect import bisect_right
import json
R=Path(__file__).resolve().parent
v=json.loads((R/'r08-boundary-moments40.json').read_text());M=max(hi for lo,hi,n,g,U in v['groups'])
s=bytearray(b'\1')*(M+1);s[:2]=b'\0\0'
for p in range(2,isqrt(M)+1):
    if s[p]:s[p*p::p]=b'\0'*((M-p*p)//p+1)
ps=[p for p in range(v['z']+1,M+1) if s[p]];Q=(97,101);rows=[]
for lo,hi,n,g,U in v['groups']:
    a=ps[bisect_right(ps,lo):bisect_right(ps,hi)];assert len(a)==n
    caps=[]
    for q in Q:
        f=[0]*q
        for p in a:f[p%q]+=1
        assert f[0]==0 and sum(f)==n
        m=max(f);caps.append([m,str((int(g)*m+n-1)//n)])
    rows.append([lo,hi,n,caps])
F={11};I=[i for i,q in enumerate(v['qs']) if q not in F];results={}
for k in range(len(Q)+1):
    for J in combinations(range(len(Q)),k):
        D=sum(max(0,int(g)-sum(int(U[i]) for i in I)-sum(int(caps[j][1]) for j in J)) for (lo,hi,n,g,U),(_,_,_,caps) in zip(v['groups'],rows))
        results[','.join(str(Q[j]) for j in J)]=str(D)
print(results)
out={'scale':v['scale'],'raw':v['raw'],'bad':v['bad'],'newQ':list(Q),'forced':[11],'rows':rows,'refunds':results}
(R/'r08-boundary-newq40.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
