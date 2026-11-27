"""Directed finite-window exclusions: ordinary theta (Büthe) + short BT.

All arithmetic is exact integer/rational. No large interval is enumerated.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, log

H=4*10**18
U=401*10**16
HM=10**14
Q=10**16


def ceilq(x): return -((-x.numerator)//x.denominator)
def floorq(x): return x.numerator//x.denominator

def up(x): return F(ceilq(x*Q),Q)
def down(x): return F(floorq(x*Q),Q)

def sqrt_hi(n): return isqrt(n)+(isqrt(n)**2<n)

@lru_cache(None)
def logb(x):
    x=F(x); j=0
    while x>=2: x/=2; j+=1
    while x<1: x*=2; j-=1
    def core(y):
        z=(y-1)/(y+1); n=24
        a=2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
        b=a+2*z**(2*n+1)/((2*n+1)*(1-z*z))
        return a,b
    a,b=core(x); l,u=core(F(2))
    if j>=0:return down(a+j*l),up(b+j*u)
    return down(a+j*u),up(b+j*l)


def error_top(upper,hmax=HM):
    # Exact use of both (1.6) and (1.7) in Büthe's Theorem 2.
    assert H-hmax-2>=1423 and upper<=10**19
    return F(195,100)*sqrt_hi(upper)-F(5,100)*isqrt(H-hmax-2)


def decompositions(active,mode):
    phi={9:6,25:20}
    rows=[tuple((q,F(1,phi[q])) for q in active)]
    if mode.startswith('CRT') and active==(9,25):
        rows.extend([((9,F(1,6)),(75,F(1,40)),(225,F(1,60))),
                     ((25,F(1,20)),(45,F(1,8)),(225,F(1,30)))])
    return rows

def directional(h,active=(9,25),upper=U,mode='MV'):
    l=logb(upper)[1]
    def xi(q): return F('1.5613') if q==9 and 'Yamada' in mode else F('.8601') if 'Yamada' in mode else F(0)
    # Disjoint decompositions may need larger moduli. Use only h>max(q).
    s=min(sum(2*l*c/(logb(F(h,q))[0]+xi(q)) for q,c in row)
          for row in decompositions(active,mode) if all(h>q for q,c in row))
    return h*(1-s)-error_top(upper)


def threshold(active,upper=U,mode='MV'):
    # Float proposal only; exact rational monotonic endpoint checks decide.
    def xi(q):return 1.5613 if q==9 and 'Yamada' in mode else .8601 if 'Yamada' in mode else 0.
    l=log(upper); e=float(error_top(upper))
    def approx(h): return h*(1-min(sum(2*l*float(c)/(log(h/q)+xi(q)) for q,c in row)
        for row in decompositions(active,mode) if all(h>q for q,c in row)))-e
    lo=100;hi=HM
    while hi-lo>1:
        m=(hi+lo)//2
        if approx(m)>0:hi=m
        else:lo=m
    while directional(hi,active,upper,mode)<=0:hi+=1
    while directional(hi-1,active,upper,mode)>0:hi-=1
    assert directional(hi-1,active,upper,mode)<=0<directional(hi,active,upper,mode)
    return hi


def small_primes(n):
    a=bytearray([1])*(n+1);a[0:2]=b'\x00\x00'
    for p in range(2,isqrt(n)+1):
        if a[p]:a[p*p::p]=bytes((n-p*p)//p+1)
    return [p for p in range(3,n+1) if a[p]]

P=small_primes(100000)
GROUPS=[100,200,500,1000,2000,5000,10000,20000,50000,100000]

@lru_cache(None)
def group_coef(a,b,deleted):
    return F(sum((Q+p*(p-1)-1)//(p*(p-1)) for p in P if a<p<=b and p not in deleted),Q)

def square_upper(h,upper=U,deleted=(),joint=False,approx=False):
    # Primes dividing N are excluded from the bill. Other unknown primes
    # may be enlarged to a fictitious coprime target residue if necessary;
    # this defines one union of unit classes containing the true bad union.
    ell=log(upper) if approx else logb(upper)[1]
    first=next(p for p in P if p not in deleted)
    def ln(m):return log(h/m) if approx else logb(F(h,m))[0]
    def class_factor(b):
        ans=1/ln(b*b)
        if joint and b>first and h>(b*first)**2:
            f=first
            # Unit classes avoiding a single target mod f^2 are
            # f-2 classes mod f and f-1 further classes mod f^2.
            coeff1=(f-2)/(f-1) if approx else F(f-2,f-1)
            coeff2=1/f if approx else F(1,f)
            ans=min(ans,coeff1/ln(b*b*f)+coeff2/ln((b*f)**2))
        return ans
    # All grouped costs use each group's prime upper endpoint.
    bad=sum(2*ell*class_factor(p)/(p*(p-1)) for p in P if p<=100 and p not in deleted)
    for a,b in zip(GROUPS,GROUPS[1:]):
        coef=group_coef(a,b,deleted)
        bad+=2*ell*(float(coef) if approx else coef)*class_factor(b)
    bad+=ell*F(h+1,h)/GROUPS[-1]
    return bad


def square_margin(h,upper=U,deleted=(),joint=False,approx=False):
    return h*(1-square_upper(h,upper,deleted,joint,approx))-(float(error_top(upper)) if approx else error_top(upper))


def square_threshold(upper=U,deleted=(),joint=False):
    lo=10**10+1;hi=HM
    assert square_margin(lo,upper,deleted,joint,True)<0<square_margin(hi,upper,deleted,joint,True)
    while hi-lo>1:
        m=(hi+lo)//2
        if square_margin(m,upper,deleted,joint,True)>0:hi=m
        else:lo=m
    while square_margin(hi,upper,deleted,joint)<=0:hi+=1
    while square_margin(hi-1,upper,deleted,joint)>0:hi-=1
    assert square_margin(hi-1,upper,deleted,joint)<=0<square_margin(hi,upper,deleted,joint)
    return hi


def main():
    print('prime theta error ceiling',ceilq(error_top(U)))
    for top in [U,10**19]:
        print('N upper',top)
        for active in [(9,25),(9,),(25,),()]:
            ht=threshold(active,top)
            hy=threshold(active,top,'Yamada')
            h=HM-1
            margin=directional(h,active,top)
            print('active',active,'MV h threshold',ht,'Yamada(preprint)',hy,
                  'at L=1e14 margin floor',floorq(margin),
                  'distinct primes at least',floorq(margin/logb(top)[1])+1)
        for mode in ['CRT','CRT_Yamada']:
            ht=threshold((9,25),top,mode)
            margin=directional(HM-1,(9,25),top,mode)
            print(mode,'both classes threshold',ht,'margin floor',floorq(margin))
        for joint in [False,True]:
            ht=square_threshold(top,(),joint)
            print('squareful union threshold',ht,'CRT',joint,'h=1e14 margin floor',floorq(square_margin(HM-1,top,(),joint)))
        for h in [10**12,HM-1]:
            for deleted in [(),(3,),(5,),(3,5)]:
                m=square_margin(h,top,deleted)
                print('squarefree h',h,'dividing N',deleted,'upper bad density',float(square_upper(h,top,deleted)),
                      'margin floor',floorq(m))
    s=10**12
    assert square_margin(s)>0 and square_margin(s,10**19)>0
    # Dirichlet-GRH conditional comparison, exact cyclotomic root discriminants.
    lp=logb(U)[1]; root=sqrt_hi(U); pi=F('3.14159')
    d9=F(3,2)*logb(3)[1];d25=F(7,4)*logb(5)[1]
    def gm(d):return root*((lp/(2*pi)+2)*d+lp**2/(8*pi)+2)
    e9,e25,e225=map(gm,[d9,d25,d9+d25])
    assert U<2**62 and root<2003000000 and U<2000000**3
    pp=2003000000+60*2000000
    h=HM-1
    refund=max(F(0),F(h,120)-2*e225-pp)
    grh_margin=F(47,60)*h-error_top(U)-2*(e9+e25)+refund
    assert grh_margin>77*10**12
    print('conditional-GRH GM q9/25/225 single endpoint ceilings',*[ceilq(e) for e in [e9,e25,e225]],
          'refund floor',floorq(refund),'distinct-class mass lower',floorq(grh_margin))
    print('finite ordinary bounds independently complete')
    # Uniform extension of the two-class exclusion. For h=ceil(N/K),
    # each ratio s/(s-log(K*q)) decreases in s=log N.
    k=6000000
    x0=H//2
    assert logb(x0)[0]>40 and x0>=1400000000**2 and x0>=1250000**3 and x0>=4000**5
    eps=F('0.0000000193378')
    m0=eps+F('1.03883')*(F(1,1400000000)+F(1,1250000**2)+F(1,4000**4))
    assert m0<F('0.0000000201') and eps<F('0.00000001934')
    ell=logb(H)[0]
    btratio=sum(2*ell/(phi*(ell-logb(k*q)[1])) for q,phi in [(9,6),(25,20)])
    # ell lower and log(K*q) upper are both adverse since s/(s-c)
    # decreases in s and increases in c.
    ratio=k*(F('0.0000000201')+F('0.00000001934'))+btratio
    assert ratio<F('0.99')
    print('unbounded unconditional h=ceil(N/6000000): outside fraction >',float(1-ratio))
    # Johnston finite range / Schoenfeld under ordinary RH, h=ceil(N^(2/3)).
    btratio2=sum(2*ell/(phi*(F(2,3)*ell-logb(q)[1])) for q,phi in [(9,6),(25,20)])
    assert H>=1259**6 and logb(H)[0]>12
    err2=logb(H)[1]**2/(4*F(314,100)*1259)
    assert 1-btratio2-err2>F('0.17')
    print('finite unconditional or all N under RH, h=ceil(N^(2/3)): outside fraction >',float(1-btratio2-err2))

if __name__=='__main__': main()
