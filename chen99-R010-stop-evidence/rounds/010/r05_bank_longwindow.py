"""Directed BMOR Prop2.1 long-window test at N∈[4e18,4.01e18], h=N/8.
Only small wheel moduli and endpoint checks; no large prime or target scan.
"""
from fractions import Fraction as F
from functools import cache
from math import prod,isqrt
from r03_directional import H,U,sqrt_hi,logb,ceilq,floorq
from r03_finiteheight_ap import finite_error,constants,phi,bt,PP
# For uniform N choose h=floor(N/8), and h/H≥1/8.  The largest
# N is U. A bound on θ window/h can use smallest h and common endpoint e.
HW=H//8; XLO=H-HW-2
BASEERR=F(195,100)*sqrt_hi(U)
# Use original BMOR Théorème 1.2 as optional uniform fallback over same endpoints.
ELOG=(F(U,1)+F(7*U,8))/logb(F(7*H,8))[0]

@cache
def error(q):
    e,m,c=finite_error(q)
    T=constants(q)[1];d=c/T
    assert 0<d<F(XLO-4,m*(XLO-2))
    # e is per endpoint ψ; θ lower loses all prime powers once; upper does not.
    rel=2*e*phi(q)/HW
    c0=F(1,840) if q<=10**4 else F(1,160)
    theta=c0*ELOG
    return e,m,c,rel,min(2*e+PP,theta),min(2*e,theta)

@cache
def bounds(q):
    # Actual θ/h; q is reduced squarefree combination (or prime power).
    if q==1:return F(1)-BASEERR/HW,F(1)+BASEERR/HW
    v=phi(q)
    if q<=10**5:
        _,_,_,_,loerr,hierr=error(q)
        lo=max(F(0),F(1,v)-loerr/HW);hi=F(1,v)+hierr/HW
    else:lo=F(0);hi=F(10**30)
    # BT θ/h uniform on h>=HW.
    if q<HW:hi=min(hi,2*logb(U)[1]/(v*logb(F(HW,q))[0]))
    else:hi=min(hi,logb(U)[1]*(F(1,q)+F(1,HW)))
    return lo,hi

@cache
def root(q,ps):
    if q>10**5 or not ps:return bounds(q)
    r=ps[-1];l,u=root(q,ps[:-1]);a,b=root(q*r,ps[:-1]);return max(F(0),l-b),u-a

if __name__=='__main__':
    print('N range',H,U,'h range',HW,U//8,'lower endpoint',XLO,'PP',PP)
    for q in (3,5,7,11,13,17,19,23,29,31,35,105,231,385,1001,1155,3003,5005,10007,15015,30030,50021,100000):
        e,m,c,rel,lo,hi=error(q);a,b=bounds(q)
        print('q',q,'phi',phi(q),'m,c',m,c,'Eceil',ceilq(e),'relative psi',float(rel),'actual interval rel',float(a*phi(q)),float(b*phi(q)))
    ps=(3,5,7,11,13,17,19,23,29)
    for k in range(len(ps)+1):
        a,b=root(1,ps[:k]);ideal=prod(F(r-2,r-1) for r in ps[:k]);print('wheel through',ps[k-1] if k else 1,'ideal',float(ideal),'root lo/hi',float(a),float(b),'lo/ideal',float(a/ideal))
