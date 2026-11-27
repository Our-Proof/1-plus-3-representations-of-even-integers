"""Uniform massive Goldbach multiplicity in short windows with scalable prime anchors."""
from fractions import Fraction as F
from math import factorial
from r05_dyadic import log, decimals

def exp_lo(t):return sum(F(t)**j/factorial(j) for j in range(120))
L0=42;u0=F(126,5);Ulow=87*10**9
assert exp_lo(u0)>Ulow
assert Ulow>16*10**9
# For y>=e^u0/2>e^20, use Broadbent Table 14 m=9.1639e-5, M=4.2676e-5.
# Both <=1e-4, so theta(U)-theta(U/2)> f U/2.
f=F('.9997'); assert log(F(Ulow,2))[0]>20
# Bounds on Euler sums, independently verified in r02_rv_tail.py.
# sum_{1<d<=1e4} g(d)<7; sum_{1<d<=1e4} g(d)/phi(d) in (.74261,.743);
# sum_{d>=1}g(d)/phi(d)<1.743; sum_{d>=1}g(d)/sqrt(d)<2.5.
# Same three classes of odd moduli d as r02; all anchor residues reduced.
k1=u0/(f*(u0-F('.694')))
k2=2*u0/(f*(u0/2-F('.694')))
# u0*exp(-u0/4) etc decrease thereafter; directed exponential lower bounds.
assert exp_lo(u0/4)>544 and exp_lo(u0/2)>296000
E1=k1*(F('.743')+F(21,840)/(u0-F('.694')))
E2=k2*(F('1.743')-1-F('.74261'))
E3=F('2.5')/f*(u0/544+2*u0/296000)
Tcap=(1+E1+E2+E3)/2
print('T/s² <',decimals(Tcap+F(1,10**12)))
# H>=x/log^3 x. U/H<=L³ exp(-2L/5) decreasing for L>=42.
# theta endpoints: each absolute bound eta*x/log^3 x, using lower log L.
eta=F('.024334'); c=F('.947')
assert exp_lo(F(84,5))>19*10**6
E=F(42**3,19*10**6)+eta*(2+F(1,42**3))
assert E<1-c
assert exp_lo(42)/42**3>10**12
population=F(1,2)+F(1,10**12)
# s>= f exp(.6L)/(1.2L). M/H >= c*s/(L+.7).
# L(L+.7) exp(-.6L) decreasing L>=42.
m0=c*f*Ulow/(F(6,5)*L0*(L0+F('.7')))
print('M/H >',decimals(m0))
# RV valid A=5 because L-3log L>29; the ratio below decreases on [42,infty).
d=3*log(42)[1]
assert 42-d>29
assert 3*log(42)[0]>8
rate=(42+F('.7'))**2/((42-d)*(42-d+5))
C=F('1.320324')
collision=16*C*Tcap*rate/c**2
for k,claim in ((10**6,F(1,19)),(10**7,F(1,25))):
    assert m0>(k-1)*population
    lower=(1-(k-1)*population/m0)**2/(population*(1/m0+collision))
    print('distinct prime addends',k,'fraction >',decimals(lower))
    assert lower>claim
