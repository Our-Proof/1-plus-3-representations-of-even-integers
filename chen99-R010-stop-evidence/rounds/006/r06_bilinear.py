"""Absolute costs for the two-prime character sum and Abel high conductors."""
from decimal import Decimal as D, getcontext

getcontext().prec=48
u,delta,a = D('.74'),D('.001'),D('.08')
ell=(1+delta).ln()
for L in (D(1000),D(2000)):
    tau=10*delta.sqrt()/L
    coeff=(1+delta)*L**2/(2*u) * D('.255')*L/ell
    lead=coeff*tau*D('2.6')/L**4
    # sqrtX>=exp(L/3), sqrtY>=exp(.04L), R0=exp(.04L).
    cross=coeff*tau*D('.55')*L*(1+L/2)*((-L/3).exp()+(-a*L/2).exp())
    inv=coeff*tau*D('.55')*L*(-a*L/2).exp()
    small=coeff*D('4.4')*L**3*(-D('.15')*L).exp()
    restore=coeff*L**2*(-a*L).exp()
    print(L,lead,cross,inv,small,restore,'sum',lead+cross+inv+small+restore)
