"""Exact signed cubic-lift obstruction to three factors all +/-1 modulo F.

The caller must separately prove every prime divisor of q is +/-1 modulo F.
This module tests the finite integer algebra, without factoring large q or e3.
"""
from math import isqrt,prod

def cubic_value(x,e1,e2,e3):
    return ((x-e1)*x+e2)*x-e3

def integer_root(e1,e2,e3,U):
    d=e1*e1-3*e2
    if d<=0:
        intervals=((-U,U,True),)
    else:
        r=isqrt(d);square=r*r==d
        fminus=(e1-r)//3
        if not square and (e1-r)%3==0:fminus-=1
        fplus=(e1+r)//3
        cminus=fminus if square and (e1-r)%3==0 else fminus+1
        cplus=fplus if square and (e1+r)%3==0 else fplus+1
        intervals=((-U,fminus,True),(cminus,fplus,False),(cplus,U,True))
    for lo,hi,increasing in intervals:
        lo=max(lo,-U);hi=min(hi,U)
        while lo<=hi:
            m=(lo+hi)//2;v=cubic_value(m,e1,e2,e3)
            if v==0:return m
            if (v<0)==increasing:lo=m+1
            else:hi=m-1
    return None

def roots(e1,e2,e3,U):
    if not e3:return None
    a=integer_root(e1,e2,e3,U)
    if a is None:return None
    c=a-e1;d=e2+a*c
    assert a*d==e3
    disc=c*c-4*d
    if disc<0:return None
    r=isqrt(disc)
    if r*r!=disc or (r-c)%2:return None
    b=(-c-r)//2;z=(-c+r)//2
    if not all(1<=abs(x)<=U for x in (a,b,z)):return None
    assert a+b+z==e1 and a*b+a*z+b*z==e2 and a*b*z==e3
    return a,b,z

def three_factors(q,F):
    """Return a positive three-factor decomposition or None.

    Completeness requires q>1, (F-1)^4>q, q == +/-1 modulo F, and
    all prime factors of q are +/-1 modulo F.  An output always gives a
    literal three-factor product, even without the last premise.
    """
    assert q>1 and F>=3 and (F-1)**4>q and q%F in (1,F-1)
    sigma=1 if q%F==1 else -1
    R=(sigma*q-1)//F
    U=F-2;cap=3*U
    for e1 in range(-cap+(R+cap)%F,cap+1,F):
        r=(R-e1)//F
        for e2 in range(-cap+(r+cap)%F,cap+1,F):
            e3=(r-e2)//F
            if not 1<=abs(e3)<=U:continue
            zs=roots(e1,e2,e3,U)
            if zs is None:continue
            fs=tuple(F*abs(z)+(1 if z>0 else -1) for z in zs)
            assert min(fs)>=F-1 and prod(fs)==q
            return fs
    return None

def factor_small(q):
    n=q;out=[]
    for p in range(2,isqrt(q)+1):
        while n%p==0:out.append(p);n//=p
        if n==1:break
    if n>1:out.append(n)
    return out

def selftest():
    count=0;triples=0
    for F in (3,9,27,81):
        for q in range(2,min(2001,(F-1)**4)):
            fs=factor_small(q)
            if not all(p%F in (1,F-1) for p in fs):continue
            assert bool(three_factors(q,F))==(len(fs)==3),(q,F,fs)
            count+=1;triples+=len(fs)==3
    # Synthetic signed three-factor products also exercise repeated roots and
    # both signs even when the factors themselves are not prime.  The algebra
    # must still recover a three-factor product in every such case.
    from itertools import combinations_with_replacement
    synthetic=0
    for F in (3,9,27,81):
        for zs in combinations_with_replacement(tuple(range(-6,0))+tuple(range(1,7)),3):
            q=prod(F*abs(z)+(1 if z>0 else -1) for z in zs)
            if q>=(F-1)**4:continue
            fs=three_factors(q,F)
            assert fs and prod(fs)==q,(F,zs,q)
            synthetic+=1
    print('signed cubic lift exact comparisons',count,'three-prime cases',triples,
          'synthetic signed triples',synthetic)

if __name__=='__main__':selftest()
