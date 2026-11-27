"""Directed real-mass error region for the updated ordinary P2 and D9 budgets."""
from fractions import Fraction as F
from math import isqrt
P=[p for p in range(17,5001) if all(p%d for d in range(2,isqrt(p)+1))]
assert len(P)==663
x=[F(1,p-1) for p in P];H=sum(x);E2=(H*H-sum(t*t for t in x))/2
E3=(H**3-3*H*sum(t*t for t in x)+2*sum(t**3 for t in x))/6
M=10079503918050280;L=4791928326333699;R=20000;tail=118361583111
A1=M*H;A2=M*E2;A3=M*E3
c2=3-2*H+E2;c9=27-19*H+11*E2
margin2=3*(L-R)-c2*M;margin9=27*(L-R-tail)-c9*M
assert c2>0 and c9>0 and margin2>0 and margin9>0
floor=lambda q:q.numerator//q.denominator
print('H,E2,E3',float(H),float(E2),float(E3))
print('positive mass slack coefficients P2,D9',float(c2),float(c9))
print('P2 strict lower margin',floor(margin2),'D9 strict lower margin',floor(margin9))
print('D9 A3 demand negative upper',float(-margin9/3))
for name,d,a,b in [('P2',margin2,2*A1,A2),('D9 (A3>=0)',margin9,19*A1,11*A2)]:
    print(name,'e1 only fractional tolerance',float(d/a),'e2 only',float(d/b),'common',float(d/(a+b)))
    for z in (F(0),F('0.001'),F('0.002'),F('0.003'),F('0.004')):
        rem=(d-a*z)/b
        print('  e1 fraction',str(z),'max e2 fraction',float(rem))
# If a given domain independently proves e1<epsilon1*M*H and e2<epsilon2*M*E2,
# these simple rectangular/rational choices are immediately sufficient for P2.
for a,b in [('0.0038','0.0038'),('0.004','0.003'),('0.003','0.006'),('0.002','0.010'),('0.001','0.014')]:
    slack=margin2-2*A1*F(a)-A2*F(b);print('P2 rectangle',a,b,'slack',floor(slack));assert slack>0
# Current independent true A3 below 1e11 changes D9 by <=3e11, negligible here;
# the full true D9 gain is unknown and never set equal to its ideal value.

# General auxiliary dividing mask: remove its categories because actual bad
# m is a unit modulo every auxiliary p, so N-p? Here F_p counts m==N mod p;
# if p|N its hit count is exactly zero.
print('ordinary arbitrary mask, u=sum 1/(p-1), v=sum 1/(p-1)^2')
for u in [F('0.005'),F('0.008'),F('0.01'),F('0.011'),F('0.012')]:
    slack=margin2-M*((2-H)*u+u*u) # v<=u^2
    print('mask u cap',str(u),'conservative P2 error margin',floor(slack))
for p in P:
    u=F(1,p-1);new=margin2-M*((2-H)*u+u*u)
    if new>0:
        print('smallest single divisor with positive ideal P2 margin',p,'remainder floor',floor(new));break
for m in (10000000000000000,9900000000000000,9800000000000000,9700000000000000,9500000000000000):
    dd=3*(L-R)-c2*m
    print('reduced actual mass upper',m,'margin',floor(dd),'common relative tolerance',float(dd/(m*(2*H+E2))))

# Later independently-recorded improved L and M; preserve earlier task benchmark.
Q=sum(t*t for t in x);Hvar=H-Q
for nL,nM in [(4813336234953901,M),(4813336234953901,10026756535672939)]:
    d=3*(nL-R)-c2*nM;d9=27*(nL-R-tail)-c9*nM
    assert d>0 and d9>0
    print('updated L,M',nL,nM,'P2 slack',floor(d),'common relative tolerance',float(d/(nM*(2*H+E2))),
          'D9 slack',floor(d9),'A3 demand',float(-d9/3))
    # V=sum_m(K-H)^2; since A2=sum_m(K^2-K)/2,
    # 2e1+e2=(5/2-H)e1 + (V-m*(H-Q))/2, an exact identity.
    print('mean-variance admissible; ideal mean variance excess',float(2*d/(nM*Hvar)),
          'ideal V mean relative shortfall',float(d/(nM*(F(5,2)-H)*H)))
