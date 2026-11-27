"""Short-window Goldbach multiplicity proportional to x/log²x via fixed long input."""
from fractions import Fraction as F
from math import isqrt,factorial
from r05_dyadic import log,decimals
C=F('1.320324'); eta=F('.024334'); L0=42
D=10_000
assert log(2*10**18)[0]>42
assert sum(F(42)**j/factorial(j) for j in range(120))/42**3>10**12
bits=bytearray(b'\x01')*(D+1);bits[:2]=b'\0\0'
for p in range(2,isqrt(D)+1):
    if bits[p]:bits[p*p::p]=b'\0'*((D-p*p)//p+1)
# g2(p)=((p-1)/(p-2))^2-1; S(N)^2=sum_{d|N}g2(d).
P=P_half=F(1)
for p in range(3,D+1,2):
    if bits[p]:
        g=F(2*p-3,(p-2)**2)
        P*=1+g/p
        P_half*=1+g*F(10**6,isqrt(p*10**12))
# g2(p)<=4/p for p>=5 (equiv 2p²-13p+16>=0 holds p>=5? verify below).
# At p=5: g2=7/9<4/5; polynomial actually 2p²-13p+16=1.
assert 2*D**2-13*D+16>0
P/=1-F(4,D-1)
P_half/=1-F(81,1000)
assert P<F('2.641') and P_half<7
print('Euler P1,P_half upper',float(P),float(P_half))
# Since h>=x/L³, sqrt(2x)/h<=sqrt(2)L³exp(-L/2) decreases L>=42.
E21=sum(F(21)**j/factorial(j) for j in range(90))
assert E21>10**9
S2=F('2.641')+21*F(42**3,10**9)
assert S2<F('2.643')
# theta p in (x/4,x/2], q in (x-p,x+h-p].
assert log(4)[1]<F('1.4') and log(2)[1]<F('.7')
assert 3*eta/(42-F('1.4'))**3<F('.001')
# For L>=42, (L/(L-.7))^3 and (1.5+1/L³) both decrease.
assert eta*(F(3,2)*42**3+1)/(42-F('.7'))**3<F('.04')
# M/H >= (.999*.96)/(4 L(L+.7)) x. n/H<=.5+1e-12.
pop=F(1,2)+F(1,10**12)
Mscale=F('.999')*F('.96')/4*F(42,1)/F('42.7')
# M >= h*Mscale*x/L². RV with a=-1,b=N over length x/4 gives
# R(N) <= 2 C x S(N) / L² because log(x/4)>=40.6 and A=7.5,
# denominator >= (L-1.4)*(L+6.1)>L².
assert 42-F('1.4')>36 and F('4.7')*42>F('8.54')
# For k=ceil(delta*x/L²), sum over R>=k >= M-(k-1)n >= M-delta*x/L²*n.
for delta,target in [(F(1,10),F(1,200)),(F(1,5),F(1,300)),(F(1,4),F(1,500))]:
    # Sum_{N in G} R <= (2C x/L²)*sqrt(G*sum_{N in window}S²).
    # Sum S² <= h/2*S2.  G/n >= 2*(Mscale-delta*pop)^2/(4 C²*S2*pop).
    assert Mscale>delta*pop
    den=2*C*C*S2*pop
    value=(Mscale-delta*pop)**2/den
    print('ceil',delta,'*x/L², proportion >',decimals(value))
    assert value>target

# Hölder improves Cauchy: for integer j>=2, sum S^j bounded by
# Euler moments, and sum_{N in G} S <= |G|^(1-1/j) (sum S^j)^(1/j).
# For p>D, g_j(p)=(1+1/(p-2))^j-1 <= j/(p-2-j) <= 2j/p.
# The first inequality follows by bounding binomial coefficients by j^ell.
# Fixed-point directed products keep computation small.
B0=10**12
from math import ceil
for j in (8,9,10):
    a=b=B0
    for p in range(3,D+1,2):
        if not bits[p]:continue
        g=F((p-1)**j-(p-2)**j,(p-2)**j)
        a=ceil(a*(1+g/p))
        b=ceil(b*(1+g*F(10**6,isqrt(p*10**12))))
    assert D>2*j+4
    prod1=F(a,B0)/(1-F(2*j,D-1))
    prodhalf=F(b,B0)/(1-F(4*j,100))
    # Sum S(N)^j <= (h/2)*moment, using sqrt(2)<1.5 and E21>10^9.
    moment=prod1+3*prodhalf*F(42**3,10**9)
    print('moment j',j,'upper',float(moment))
    for delta in (F(1,20),F(1,10),F(1,5),F(1,4)):
        surplus=Mscale-delta*pop
        # Equivalent rational powering test for the claimed fraction G/n > v.
        num=(surplus/(2*C))**j
        den=moment/2*pop**(j-1)
        lo,hi=0,10**6
        while hi-lo>1:
            mid=(lo+hi)//2
            if F(mid,10**6)**(j-1)*den<num:lo=mid
            else:hi=mid
        if j==9:
            assert F(lo,10**6)> {F(1,20):F(1,20),F(1,10):F(1,23),F(1,5):F(1,33),F(1,4):F(1,41)}[delta]
        if j==10:
            assert F(lo,10**6)> {F(1,20):F(1,20),F(1,10):F(1,23),F(1,5):F(1,32),F(1,4):F(1,40)}[delta]
        print('j',j,'ceil',delta,'*x/L², proportion >',F(lo,10**6))

# Further shrink the low/middle window to x/1,000,000.  Table 14 at log>=40
# controls q endpoints with symmetric error cap 2.1482e-8 (ordinary theta).
# All x>=2e18 give log(x/2)>40 and h>=2e12.  The x/L^3 case above covers
# yet shorter windows for large L; the union gives min(x/1e6,x/L^3).
assert 42-F('.7')>40
assert F('2.1482e-8')*(F(3,2)*10**6+1)<F('.04')
# Reuse the j=10 products; for the integer-cap tail replace L³ by 10^6.
assert j==10
moment_fixed=prod1+3*prodhalf*F(10**6,10**9)
print('fixed 1e-6 relative window, moment upper',float(moment_fixed))
for delta,target in [(F(1,20),F(1,20)),(F(1,10),F(1,23)),(F(1,5),F(1,33)),(F(1,4),F(1,41))]:
    num=((Mscale-delta*pop)/(2*C))**j
    den=moment_fixed/2*pop**(j-1)
    lo,hi=0,10**6
    while hi-lo>1:
        mid=(lo+hi)//2
        if F(mid,10**6)**(j-1)*den<num:lo=mid
        else:hi=mid
    print('fixed window ceil',delta,'*x/L² proportion >',F(lo,10**6))
    assert F(lo,10**6)>target

# At higher L table 14 further reduces the required relative window while
# retaining the same moment_fixed bound.  For each floor L0, e^(L0/2)>r*1000
# gives r/sqrt(x)<1e-3 = 1e6/1e9, and e^L0/r>1e12.
def exp_lower(t):return sum(F(t)**i/factorial(i) for i in range(150))
for l,r,lb,eps in [(F('45.7'),2*10**6,45,F('1.1084e-8')),
                   (F('50.7'),2*10**7,50,F('1.1344e-9')),
                   (F('60.7'),2*10**9,60,F('1.2312e-11')),
                   (F('70.7'),9*10**9,70,F('2.7930e-12'))]:
    assert l-F('.7')>=lb and log(2)[1]<F('.7')
    assert eps*(F(3,2)*r+1)<F('.04')
    assert exp_lower(l/2)>r*1000 and exp_lower(l)>r*10**12
    print('same four fractions for L>=',l,'and H/x>=1/',r)

# Low-end finite theta bound + cube-root Rankin tail. By Buthe theorem 2,
# x<=5e18 ensures q endpoint <=1.75 x<=8.75e18<1e19.
# theta(y)-theta(z) >= y-z-1.95 sqrt(y) for these endpoints.
# sqrt(y)<=sqrt(1.75x)<(4/3)sqrt(x).
r=2*10**7
assert F(4,3)**2>F(7,4)
assert 1400*10**6 < isqrt(2*10**18)
assert F('1.95')*F(4,3)*r/(1400*10**6)<F('.04')
# New B_{1/3}=sum_d g_10(d)/d^(1/3), directed cube roots.
def icbrt(n):
    l=0;h=1<<((n.bit_length()+2)//3)
    while h-l>1:
        m=(h+l)//2
        if m**3<=n:l=m
        else:h=m
    assert l**3<=n<(l+1)**3
    return l
root_scale=10**6
prod_third=B0
for p in range(3,D+1,2):
    if not bits[p]:continue
    g=F((p-1)**j-(p-2)**j,(p-2)**j)
    prod_third=ceil(prod_third*(1+g*F(root_scale,icbrt(root_scale**3*p))))
# Tail sum <= 6j/D^(1/3) < 60/21 <3; e^3<21 by Maclaurin.
assert 21**3<D
s3=sum(F(3)**i/factorial(i) for i in range(20))
assert s3+F(3)**20/factorial(20)/(1-F(3,21))<21
prod_third=F(prod_third,B0)*21
assert exp_lower(28)>14*10**11
# (2x)^(1/3)/h <= 1.3 r/x^(2/3); population <= .5+1e-11.
assert F(13,10)**3>2
pop_low=F(1,2)+F(1,10**11)
moment_low=prod1+F(26,10)*prod_third*r/(14*10**11)
print('low-end cube-root tail product <',float(prod_third),'moment upper',float(moment_low))
for delta,target in [(F(1,20),F(1,20)),(F(1,10),F(1,23)),(F(1,5),F(1,33)),(F(1,4),F(1,41))]:
    num=((Mscale-delta*pop_low)/(2*C))**j
    den=moment_low/2*pop_low**(j-1)
    lo,hi=0,10**6
    while hi-lo>1:
        mid=(lo+hi)//2
        if F(mid,10**6)**(j-1)*den<num:lo=mid
        else:hi=mid
    print('low-end H/x>=1/2e7 ceil',delta,'*x/L² proportion >',F(lo,10**6))
    assert F(lo,10**6)>target
