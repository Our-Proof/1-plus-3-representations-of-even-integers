"""Extend existing boundary invalid-strip caps to the additional mod-3 event."""
from pathlib import Path
from math import isqrt
from bisect import bisect_right
import json
R=Path(__file__).resolve().parent
v=json.loads((R/'r08-boundary-moments40.json').read_text());M=max(hi for lo,hi,n,g,U in v['groups'])
s=bytearray(b'\1')*(M+1);s[:2]=b'\0\0'
for p in range(2,isqrt(M)+1):
    if s[p]:s[p*p::p]=b'\0'*((M-p*p)//p+1)
ps=[p for p in range(v['z']+1,M+1) if s[p]]
u=[]
for lo,hi,n,g,U in v['groups']:
    f=[0]*3
    for p in ps[bisect_right(ps,lo):bisect_right(ps,hi)]:f[p%3]+=1
    assert not f[0] and sum(f)==n
    # For every fixed b,c units, the event abc=N mod3 excludes one unit a class.
    u.append([lo,hi,n,max(f),str((int(g)*max(f)+n-1)//n)])
out={'scale':v['scale'],'raw':v['raw'],'bad':v['bad'],'upper3':u}
(R/'r08-boundary3.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
for F in [{7,11,13},{7,11,17},{7,11,19},{7,13,17},{7,13,19},{7,11,23}]:
    d=sum(max(0,int(g)-int(U5)-sum(int(x) for q,x in zip(v['qs'],U) if q not in F)) for (lo,hi,n,g,U),(_,_,_,_,U5) in zip(v['groups'],u))
    print(sorted(F),d)
