"""Uniform shrinkage of all nontrivial raw weights improves the three-order conditional criterion."""
from fractions import Fraction as F
from math import prod,ceil
from r07_cap_pair_moment import coefficients,FS,L,M,LIMIT
R=20000;Lstar=LIMIT-R
# Complete high positive cost already verified from old weights.
U=580374535243757
C=coefficients();A=[sum((v/prod(p-1 for p in FS[d]) for d,v in L.items() if len(FS[d])==j),F(0)) for j in range(1,4)]
s=sum(A);q=sum(C[:4])-1-2*s
opt=-M*s/(M*q+U)
print('s, q, optimum tau',float(s),float(q),float(opt))
print('max admissible U at best tau',int(M*(s*s/(1-F(Lstar,M))-q)))
for tau in (F(1),F(9,10),F(37,40),F(13,14),F(93,100),F(19,20)):
    c=[F(1)]+[tau*tau*C[j]+2*tau*(1-tau)*A[j-1] for j in range(1,4)]
    high=tau*tau*U;low=M*sum(c[:3]);refund=-M*c[3];entire=low-refund+high
    need=low+high-Lstar
    print('tau',str(tau),'true low ideal bill',ceil(low),'ideal cubic refund floor',refund.numerator//refund.denominator,'high cost ceil',ceil(high),'cubic need integer',need.numerator//need.denominator+1,'relative ideal',float(need/refund),'margin if ideal',Lstar-ceil(entire))
    print('weighted first, second, third ideal population bases',ceil(-M*c[1]),ceil(M*c[2]),ceil(-M*c[3]))
