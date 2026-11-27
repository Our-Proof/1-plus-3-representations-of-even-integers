"""Quantitative target for actual weighted third-order hit sums.
No claim the needed true joint population inequalities already hold.
"""
from fractions import Fraction as F
from math import ceil
from r07_cap_pair_moment import coefficients,M,LIMIT,L
LIMIT=LIMIT-20_000 # reserve the primes below R; require strict positivity
C=coefficients()
plus=coefficients({d:w for d,w in L.items() if w>0})
minus=coefficients({d:w for d,w in L.items() if w<0})
C12=sum(C[:3]); T3=-C[3]; H=sum(plus[4:])+sum(minus[4:])
assert H>0 and T3>0
print('C012, ideal negative cubic, positive fourth-through-sixth weight-pairs',float(C12),float(T3),float(H))
print('ideal second-or-lower bill, cubic refund, high ideal positive pairs',ceil(M*C12),ceil(M*T3),ceil(M*H))
print('minimal cubic refund no higher payment',(M*C12-LIMIT).numerator//(M*C12-LIMIT).denominator+1,'ratio of ideal',float((C12-F(LIMIT,M))/T3))
for r in [0,1,2,3,4,F(9,2),F(47,10),5]:
    x=M*(C12+r*H)-LIMIT
    print('high positive inflation',str(r),'required cubic refund',x.numerator//x.denominator+1,'relative ideal',float(x/(M*T3)))
print('max high positive inflation if cubic ideal',float((F(LIMIT,M)-C12+T3)/H))
