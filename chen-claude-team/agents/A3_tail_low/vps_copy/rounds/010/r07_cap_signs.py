"""Exact sign certificate for raw first, second and third divisor coefficients."""
from r07_joint_audit import L,factors
from fractions import Fraction as F
from math import prod
P=[d for d in L if len(factors(d))==1]
assert len(P)==663 and all(-1<=L[p]<0 for p in P)
N2=N3=0
for d,v in L.items():
    ps=factors(d)
    if len(ps)==2:
        p,q=ps;assert 0<v<=min(-L[p],-L[q]);N2+=1
    if len(ps)==3:
        p,q,r=ps
        a,b,c=L[p],L[q],L[r]
        D,E,Ff=L[p*q],L[p*r],L[q*r]
        beta=2*(a*Ff+b*E+c*D+D*E+D*Ff+E*Ff)+2*v*(1+a+b+c+D+E+Ff)+v*v
        assert beta<0
        N3+=1
    assert len(ps)<=3
print('single, double, triple supported weights',len(P),N2,N3)
# For h>R, define missing lambda_{pq} as 0. Monotonicity of every nonzero pair above
# proves beta_{pq}=2a b+2D(1-a-b)+D^2>=0 with a,b=-lambda_p,-lambda_q in (0,1].
# For h=pqr>R, the terms 2(DE+DF+EF) are dominated respectively by
# 2c_abs D,2a_abs F,2b_abs E from the disjoint products. Hence beta_{pqr}<=0.
print('all raw beta_h at degree 1 negative, degree 2 nonnegative, degree 3 nonpositive')
