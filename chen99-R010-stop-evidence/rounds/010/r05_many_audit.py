"""Independent review of lead_many_witnesses bounds (r05_sol)."""
from fractions import Fraction as F
from math import factorial
from r05_rv import histogram
from r05_dyadic import log, decimals
s,T=histogram(99989,True)
assert s==27834 and T==F(3868947107707333,6250000)
C=F('1.320324'); c=F('.951'); f=1-3*F('1.2e-8'); population=F(1,2)+F(1,10**12)
eta=F('.024334')
for ell,anchor_loss in ((42,F(99989,10**12)),(100,F(10**6,10**21))):
    assert eta*(2+F(1,ell**3))+anchor_loss<1-c
    bound=sum(F(ell//(1 if ell==42 else 2))**j/factorial(j) for j in range(150))
    if ell==42:assert bound/42**3>10**12
    else:assert bound>10**21

def cap(ell,A):
    d=3*log(ell)[1]
    assert ell-d> (29 if ell==42 else 42)
    assert 3*log(ell)[0]>3+A
    return (ell+F('.7'))**2/((ell-d)*(ell-d+A))
# M=mH, K=kH in CS; m>=m0 and K/M²<=d/H.
# Rewrite G_k/n >= [1-(k-1)*population/m0]^2/[population*(1/m0+d)].
for ell,m0,d in [(42,c*s/F('100.7'),16*C*T/s**2*cap(42,5)/c**2),
                 (100,c*f*10**21/F(10070),16*C*F('.8781')*cap(100,8)/c**2)]:
    for k,v in [(100,F(1,24)),(256,F(1,60))]:
        assert m0>(k-1)*population
        p=(1-(k-1)*population/m0)**2/(population*(1/m0+d))
        print(ell,k,decimals(p))
        assert p>v
print('independent histogram',s,T)
