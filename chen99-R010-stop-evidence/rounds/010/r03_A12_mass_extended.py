"""Disjoint real geometry candidate: only population, no asserted moment ideality."""
from fractions import Fraction as F
from r03_A12_centered import W,WPS,PH,WI,complement,signed_min
from r03_A3_smallmod import pi_ap_bounds,li_prefix_upper
from r03_directional import P,H,logb,sqrt_hi,floorq
from math import prod
A=[p for p in P if 5000<p<=30000]
B=[p for p in P if 30000<p<=50000]
K=50000;X=(H-5001)//(30000*50000)
assert K<X and 30000*50000*X<=H-5001
raw=[0]*PH
for a in A:
    for b in B:raw[WI[a*b%W]]+=1
assert sum(raw)==len(A)*len(B)
g=complement(raw)
assert sum(g)==len(A)*len(B)*prod(p-2 for p in WPS)
lo,hi,L,_=pi_ap_bounds(W,WPS,K,X)
U=floorq(li_prefix_upper(X)+F('2.734')*sqrt_hi(X)/logb(X)[0])-sum(p<=K for p in P)-1
m=signed_min(g,lo,hi,L,U);M=-signed_min([-v for v in g],lo,hi,L,U)
print('A B c upper',len(A),len(B),X,'ab product pairs',sum(raw))
print('M_Rnew',m,M,'per-c wheel',min(g),max(g),'actual c total',L,U)
print('relative old low box lower/upper',float(F(m,169782089483425)),float(F(M,169603020200522)))
