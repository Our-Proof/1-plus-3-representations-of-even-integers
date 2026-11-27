"""Independent exact Euler-product audit of r05's macroscopic Goldbach multiplicity."""
from fractions import Fraction as Q
from math import isqrt,factorial
from r02_rv_audit import ld
D=10000;j=10
pr=[]
for n in range(3,D+1,2):
    if all(n%p for p in pr if p*p<=n):pr.append(n)
assert len(pr)==1228
# Exact rational products, no fixed-point recurrence from 05. Higher precision
# integer root lower bounds for inverse sqrt factors.
B=C=Q(1)
for p in pr:
    g=(Q(p-1,p-2)**j)-1
    B*=1+g/p
    C*=1+g*Q(10**7,isqrt(10**14*p))
# For all p>D: g<=j/(p-2-j)<=2j/p; replace primes by integers.
B/=1-Q(2*j,D-1);C/=1-Q(4*j,100)
# Rounding up at displayed integer precision gives human-readable independent caps.
ceil=lambda v:-(-v.numerator//v.denominator)
print('Euler B10 cap / C10 cap',Q(ceil(B*10**6),10**6),Q(ceil(C*10**6),10**6),flush=True)
exp_lo=lambda t:sum(Q(t)**i/factorial(i) for i in range(100))
assert exp_lo(21)>10**9 and exp_lo(42)/42**3>10**12
D10=B+3*C*Q(42**3,10**9)
assert D10<Q('4207.992')
print('D10 strict upper',Q(ceil(D10*10**6),10**6),flush=True)
# First-moment checks independently rationalized.
eta=Q('.024334');assert ld(2*10**18)[0]>42
assert 3*eta/(42-ld(4)[1])**3<Q('.001')
assert eta*(Q(3,2)*42**3+1)/(42-ld(2)[1])**3<Q('.04')
assert 42-ld(4)[1]>36 and 42*(Q(15,2)-2*ld(4)[1])>ld(4)[1]*(Q(15,2)-ld(4)[1])
a=Q('.999')*Q('.96')/4*Q(42)/Q('42.7');b=Q('.5')+Q('1e-12');twin=Q('1.320324')
for delta,claimed,rational in [(Q(1,20),Q('.051528'),Q(1,20)),(Q(1,10),Q('.044785'),Q(1,23)),(Q(1,5),Q('.031615'),Q(1,32)),(Q(1,4),Q('.025219'),Q(1,40))]:
    assert a>delta*b
    # Strict inequality equivalent to Hölder-based density claim, no root approximation.
    gap=((a-delta*b)/(2*twin))**j-(claimed*b)**(j-1)*D10/2
    assert gap>0 and claimed>rational
    print('delta / certified strict decimal / simpler fraction',delta,claimed,rational,flush=True)
