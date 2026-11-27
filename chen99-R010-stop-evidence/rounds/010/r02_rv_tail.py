"""Uniform Cauchy/RV density for all x>=exp(100), H>=x/2000."""
from fractions import Fraction as Q
from math import isqrt, factorial
from r02_rv_audit import ld,C
D=10_000;scale=10**12
spf=list(range(D+1));primes=[]
for p in range(2,D+1):
    if spf[p]==p:
        primes.append(p)
        for n in range(p*p,D+1,p):
            if spf[n]==n:spf[n]=p
# directed integer sums at scale 1e12
sumg=0;sumgphi=0
for d in range(3,D+1,2):
    n=d;a=b=1
    while n>1:
        p=spf[n];n//=p
        if n%p==0:break
        a*=p-2;b*=p-1
    else:
        sumg+=(scale+a-1)//a
        sumgphi+=scale//(a*b)
sg=Q(sumg,scale);sgp=Q(sumgphi,scale)
assert sg<7 and sgp>Q('0.74261')
# Two Euler products, using all integers rather than primes in their tails.
p1=p2=Q(1)
for p in primes[1:]:
    p1*=1+Q(1,(p-2)*(p-1))
    p2*=1+Q(10**6,(p-2)*isqrt(10**12*p))
p1/=1-Q(1,D-1) # tail sum <= telescoping sum of 1/((n-2)(n-1))
p2/=1-Q(41,1000) # tail sum <=4/sqrt(D)<.041
assert p1<Q('1.743') and p2<Q('2.5')
# Thus sum_{d>D} g(d)/phi(d) < 1.743-1-.74261.
# BMOR for odd d<=D, BT for D<d<=sqrt(U), integer hats beyond sqrt(U).
f=1-3*Q('1.2e-8') # U/2>=exp(45), Broadbent et al. Table 14
k1=Q(50)/(50-Q('.694'))/f
k2=Q(100)/(25-Q('.694'))/f
assert k1<Q('1.0141') and k2<Q('4.115')
# Verify elementary exponential bounds by positive Maclaurin partial sums.
def exp_lower(t,N=150):return sum(t**j/factorial(j) for j in range(N))
assert exp_lower(Q('12.5'))>268000 and exp_lower(Q(25))>72_000_000_000
assert exp_lower(Q(50))>10**21 and exp_lower(Q(100))>10**42
# u=log U>=50. u exp(-u/4), u exp(-u/2) decreasing.
E1=k1*(Q('.743')+3*Q(7)/(840*(50-Q('.694'))))
E2=k2*(Q('1.743')-1-Q('.74261'))
E3=Q('2.5')/f*(Q(50,268000)+Q(100,72_000_000_000))
t=(1+E1+E2+E3)/2
assert t<Q('.8781')
print('T/s² < 0.8781; terms',float(E1),float(E2),float(E3),float(t))
# First moment source U=sqrt(x), x=exp(L), L>=100.
# H>=x/2000; e<=2000 exp(-L/2)+epsilon(4001)<10^-8 only if epsilon 2.453e-12
# 4001*2.453e-12 = 9.814453e-9, leaving ample room.
e=Q('1e-8')
assert 4001*Q('2.453e-12')+Q(2000,10**21)<e
# (L+b)/s <= (2u+b)*2u e^{-u}/f, u>=50: strictly decreasing.
diag=Q('101')*100/(10**21*f)/(1-e)
Tcap=Q('.8781');A=Q('8.35')
# RV log H>=L-log(2000)>92, so threshold 82 is valid.
for m,r in [(1,1000),(1000,2000)]:
    b=ld(1+Q(1,m))[1]; c=ld(r)[1]
    assert 100-c>82
    # f(L)=(L+b)^2/((L-c)*(L-c+A)) is bounded by max(f(100), 1):
    # derivative sign linear in L-c and either monotone or one minimum.
    ratio=max(Q(1),(100+b)**2/((100-c)*(100-c+A)))
    G=2/(1+Q(4000,10**42))/(diag+16*C*Tcap*ratio/(1-e)**2)
    print('H/x between 1/'+str(r)+' and 1/'+str(m),'density >',float(G))
    assert G>Q(1,10)

# Stronger window H>=x/(log x)^3. With L>=100, E(L)=U/H+(2L³+1)eps(L)
# <= .004907 on [100,1000], and <= .058 on [1000,infinity).
# On every range, U/H<=L³ exp(-L/2) <= 10^6 exp(-50)<1e-15.
# For 1000<=L<=2000 table 14 gives eps<=2.453e-12, for L>=2000
# use Table 15 |theta(t)-t| <=57.184*t/log(t)^4.
assert Q(1,10**15)+(2*1000**3+1)*Q('2.453e-12') < Q('.004907')
assert Q(1,10**15)+(2*2000**3+1)*Q('2.453e-12') < Q('.058')
assert Q(1,10**15)+Q('57.184')*(Q(2,2000)+Q(1,2000**4)) < Q('.058')
# R(L)=(1+b/L)^2/[(1-3log L/L)(1+(A-3log L)/L)] decreases for L>=100
# since 3log L > A+3; no offset L+c effects needed.
assert 3*ld(100)[0]>A+3
for L,e in [(100,Q('.004907')),(1000,Q('.058'))]:
    b=Q('.694'); c=3*ld(L)[1]; assert L-c>82
    ratio=(L+b)**2/((L-c)*(L-c+A))
    # 2/H<=2L³ exp(-L) worst at L=100
    G=2/(1+Q(2*100**3,10**42))/(diag*(1-Q('1e-8'))/(1-e)+16*C*Tcap*ratio/(1-e)**2)
    print('H>=x/L³, L>=',L,'on theta segment, density >',float(G))
    assert G>Q(1,12)
