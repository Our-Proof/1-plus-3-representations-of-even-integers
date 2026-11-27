"""One real moment on the disjoint larger-b geometry, comparison with old box."""
from array import array
from fractions import Fraction as F
from r03_A12_centered import W,WPS,PH,WI,complement,signed_min
from r03_A3_smallmod import pi_ap_bounds,li_prefix_upper
from r03_directional import P,H,logb,sqrt_hi,floorq,ceilq
from r03_A12_batch import masks,project_max,H as AH
from math import prod
p=29;fp=p-1
A=[p for p in P if 5000<p<=30000]
B=[p for p in P if 30000<p<=50000]
K=50000;X=(H-5001)//(30000*50000)
raw=[0]*PH;rp=array('I',[0])*(fp*PH)
for a in A:
    for b in B:
        m=a*b;v=WI[m%W];u=m%p-1
        raw[v]+=1;rp[u*PH+v]+=1
assert sum(raw)==sum(rp)==len(A)*len(B)
g=complement(raw)
assert sum(g)==len(A)*len(B)*prod(p-2 for p in WPS)
lo,hi,L,_=pi_ap_bounds(W,WPS,K,X)
U=floorq(li_prefix_upper(X)+F('2.734')*sqrt_hi(X)/logb(X)[0])-sum(p<=K for p in P)-1
m=signed_min(g,lo,hi,L,U);M=-signed_min([-v for v in g],lo,hi,L,U)
print('new box population',m,M,flush=True)
projs=masks(p,True);acc=[[] for _ in projs];check=[0]*PH
for i in range(fp):
    row=complement(rp[i*PH:(i+1)*PH])
    for j,z in enumerate(row):check[j]+=z
    d=[y-fp*x for x,y in zip(row,g)]
    for a,pr in zip(acc,projs):
        T,t,n,v=pr
        a.extend(project_max(d,v,n))
assert check==g
vv=[]
for a,pr in zip(acc,projs):
    T,t,n,v=pr
    lo,hi,L,_=pi_ap_bounds(p*t,(p,)+T,K,X)
    z=F(-signed_min([-w for w in a],lo,hi,L,U),fp);vv.append((z,T))
    print('wheel',T,'D29 deficiency upper',ceilq(z),flush=True)
z,T=min(vv);cost=z*(2-AH+F(1,fp));print('best',T,'deficiency upper',ceilq(z),'relative',float(z*fp/m),'primitive P2 numerator cost upper',ceilq(cost))
