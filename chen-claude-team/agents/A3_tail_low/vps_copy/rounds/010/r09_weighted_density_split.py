"""Exact rational verification of nine integer-weighted P2 anchors.
Uses r02's RV lemma and endpoint theta inputs; no optimization claim is needed.
"""
from fractions import Fraction as F
from pathlib import Path
from math import prod
import json
from r02_rv_audit import Q,ld,C,T,s,S,fac,RV,THE,Xmin,T19,dec

THE=THE+[(70,F('2.7930e-12')),(80,F('2.6108e-12')),(90,F('2.5213e-12'))]
anchors=dict(zip(range(3,20,2),(1,2,3,4,5,4,3,2,1)))
assert all(a>=3 and a%2 and len(fac(a)) in (1,2) and w>0 for a,w in anchors.items())
W=sum(anchors.values());V=sum(w*w for w in anchors.values())
T1=sum(w*anchors[b]*prod(F(q-1,q-2) for q in set(fac(b-a))-{2}) for a,w in anchors.items() for b in anchors if b>a)
print('weighted W,V,T',W,V,T1,'normalized',dec(F(V,W*W)),dec(T1/W**2),flush=True)
rows=[(max(anchors),F(V,W*W),T1/W**2,'weighted-9'),(200,F(1,s),T/s**2,'uniform-82')]

# First 187 fine boxes cover [42.13,44], coarser boxes extend to 100.
assert ld(Xmin)[0]>F('42.13')
assert ld(F(4*10**18)*1000/1001)[0]>F('42.83')
boxes=[(F(i,100),F(i+1,100)) for i in range(4213,4400)]+[(F(i,10),F(i+1,10)) for i in range(440,1000)]
min_worst=(F(1),None,None);min_uniform=(F(1),None);min_weighted=(F(1),None)
allBest=[]
for large in [False,True]:
 b=ld(2 if large else F(1001,1000))[1]
 min_worst=(F(1),None,None);min_uniform=(F(1),None);min_weighted=(F(1),None)
 for l,u in boxes:
     if not large and l<F(4283,100):continue
     r=F(1000) if large else u**3;c=ld(1000)[1] if large else 3*ld(u)[1]
     cap=[val for lb,val in THE if l>=lb][-1]
     A=[val for lb,val in RV if l-c>=lb][-1]
     values=[]
     for U,v,t,label in rows:
         e=U*r/Xmin+cap*(2*r+1)
         if u+b<T19:e=min(e,U*r/Xmin+F('1.95e-9')*r)
         assert e<1
         den=v*(u+b)/(1-e)+16*C*t*(u+b)**2/((l-c)*(l-c+A)*(1-e)**2)
         lower=2/den/(1+2*r/Xmin)
         values.append((lower,label))
     best,label=max(values)
     if best<min_worst[0]:min_worst=(best,(l,u,A),label)
     min_weighted=min(min_weighted,(values[0][0],(l,u,A)),key=lambda x:x[0])
     min_uniform=min(min_uniform,(values[1][0],(l,u,A)),key=lambda x:x[0])
 print('large H' if large else 'small H','combined finite lower',dec(min_worst[0]),min_worst[1:],flush=True)
 allBest.append(min_worst[0])
assert min(allBest)>F(1,12)
print('overall finite',dec(min(allBest)))
