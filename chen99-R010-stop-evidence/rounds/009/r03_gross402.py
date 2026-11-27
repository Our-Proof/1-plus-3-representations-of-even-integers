"""Independent aggregate of the unclipped rectangular mass, by the 53 height slabs."""
from bisect import bisect_left, bisect_right
from math import isqrt
from pathlib import Path
import json, sys
cfg=json.loads(Path(sys.argv[1]).read_text())
A,B,z,T=int(cfg['A']),int(cfg['B']),cfg['z'],cfg['T']
E,U,R=cfg['e'],cfg['pi'],cfg['right']
bmax=cfg['maxb']; D=cfg['bstep']
mesh={z,bmax}
b=z
while b<bmax:
    b=min(bmax,b+b//D);mesh.add(b)
for lo,hi,_,_ in cfg['g']:mesh.update((lo,hi))
mesh=sorted(mesh)
f=bytearray([1])*(bmax+1);f[:2]=bytes(2)
for p in range(2,isqrt(bmax)+1):
    if f[p]:f[p*p::p]=bytes((bmax-p*p)//p+1)
cuts=[];prev=tot=0
for x in mesh:
    tot+=f.count(1,prev,x+1)
    cuts.append(tot);prev=x+1
cost=0
xs=[(u,h,int(v)) for u,h,v in cfg['layers']]
for lo,hi,na,pi0 in cfg['g']:
    for j in range(1,len(E)):
        if E[j]<=lo:continue
        v=max(lo,E[j-1])
        p=(lo+1)*(v+1)
        q=hi*R[j]
        ceiling=min(E[j],bmax,(B-1)//p)
        if ceiling<=lo:break
        nc=U[j]-max(pi0,U[j-1])
        for u,span,XP in xs:
            smallest=max(lo+1,(2*(A-2)*u+10**6*(T+2)*q-1)//(10**6*(T+2)*q))
            largest=min(ceiling,(B-XP)//p)
            if smallest>largest:break
            bottom=bisect_left(mesh,smallest)-1
            top=bisect_left(mesh,largest)
            cost+=span*na*nc*(cuts[top]-cuts[bottom])
cert=json.loads((Path(__file__).resolve().parent/'r08-layer402.json').read_text())
assert cost==int(cert['gross'])
print('exact gross millionths',cost)
