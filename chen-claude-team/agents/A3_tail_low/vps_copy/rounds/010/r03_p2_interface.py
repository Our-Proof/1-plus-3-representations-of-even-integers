"""Numerical requirements and finite negative budgets for the near-N P2 interface.

A negative budget is a failure of these particular upper bounds, not a lower
bound for the true exceptional mass.
"""
from fractions import Fraction as F
from itertools import product
from r03_directional import H,U,HM,P,logb,ceilq,floorq,error_top,square_margin


def cbrt(n):
    a=0;b=1
    while b**3<=n:b*=2
    while b-a>1:
        m=(a+b)//2
        if m**3<=n:a=m
        else:b=m
    assert a**3<=n<(a+1)**3
    return a


def pair_bound(h,r,s,earlier):
    # Squarefree bad d with first two factors r,s.  Conditions may be
    # dropped for a valid upper bound.  Use the best directed BT split.
    lg=logb(U)[1]; rows=[]
    for er,es in product((1,2),repeat=2):
        for mask in product((0,1),repeat=len(earlier)):
            m=r**er*s**es
            c=F(1,r-1 if er==1 else r)*F(1,s-1 if es==1 else s)
            for q,b in zip(earlier,mask):
                if b: m*=q;c*=F(q-2,q-1)
            if m<h:rows.append((2*h*lg*c/logb(F(h,m))[0],m,c,er,es,mask))
    return min(rows)


def singular_cap(excluded):
    # N is even; for a fixed number of other distinct prime divisors,
    # the product and the singular ratio are extremized by smallest primes.
    n=2; s=F(1); used=[]
    for p in P:
        if p in excluded:continue
        if n*p>U:
            assert n<=U<n*p
            return s,n,used,p
        n*=p;s*=F(p-1,p-2);used.append(p)
    raise AssertionError


def rv_pair(L,r,s,sn):
    # Only d=r*s*t with t prime. Variable t lives in length X=L/(rs).
    x=F(L,r*s);l=logb(x)[0]
    table=[(24,0),(25,1),(26,2),(27,3),(28,4),(29,5),(31,6),(34,7),(36,F(15,2)),(42,8)]
    A=max(v for k,v in table if l>=k)
    ratio=F(r-1,r-2)*F(s-1,s-2)*sn
    return 8*F('1.320324')*x*logb(U)[1]*ratio/(l*(l+A)),l,A


def main():
    h=HM-1;L=h+1;z=cbrt(L)
    assert z**3<=L<(z+1)**3
    hs=ceilq(error_top(U));zs=cbrt(hs+1)
    print('h, cube cutoff, positive linear sieve D strictly above',h,z,z*z)
    print('first possible ordinary theta positive h',hs,'cube cutoff',zs,'D strictly above',zs*zs)
    print('h maximum for z^2<1e5',317**3-2)
    assert z*z>10**5 and zs*zs>10**5 and 317**3-2<hs
    bt3=h*logb(U)[1]/logb(F(h,3))[0]
    bmor3=F(h,2)+2*F('0.0004015')*U/logb(U)[0]
    assert min(bt3,bmor3)>h
    print('3 not dividing N: single bad q3 upper budget BT/BMOR',ceilq(bt3),ceilq(bmor3))
    available=square_margin(h,U,(),True)
    u35=pair_bound(h,3,5,())
    u37=pair_bound(h,3,7,(5,))
    assert u35[1:3]==(225,F(1,15)) and u37[1:3]==(2205,F(1,28))
    negative=available-u35[0]-u37[0]
    assert negative<-10**13
    print('CRT squarefree lower mass floor',floorq(available),'BT pair35/37 cap ceilings',ceilq(u35[0]),ceilq(u37[0]),'partial budget floor',floorq(negative))
    sn,n,used,nextp=singular_cap((3,5,7))
    assert sn<F('1.733')
    print('singular cap for (N,210)=2',n,used,nextp,'ratio',str(sn))
    partial=F(0)
    for r,s in [(3,5),(3,7),(3,11)]:
        fee,l,A=rv_pair(L,r,s,sn)
        partial+=fee
        print('RV exact-three pair',r,s,'cap',ceilq(fee),'log t lower',float(l),'A',A)
    assert available-partial<-4*10**12
    print('RV exact-three partial budget floor',floorq(available-partial))

if __name__=='__main__':main()
