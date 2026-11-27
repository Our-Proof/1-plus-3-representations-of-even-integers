"""Uniform density in h >= x/log(x)^3 windows, with rational endpoint bounds."""
from fractions import Fraction as F
from r05_dyadic import log
from r02_rv_tail import Tcap, C, f, exp_lower

# Recompute the exact 82-anchor bound separately in r05_rv_small.
s=82
T=F(878453893202673938,176478883818237)
c=F(951,1000)
eta=F(24334,10**6)
assert exp_lower(F(42))/42**3>10**12
assert exp_lower(F(50))>10**21
# For all L>=42, 199/h < 199/10^12. For L>=100, sqrt(x)/h <= L³exp(-L/2).
for loss in [F(199,10**12),F(100**3,10**21)]:
    assert eta*(2+F(1,42**3))+loss < 1-c

def ratio(bottom,add):
    # Both (3 log L)/L and (3 log L-A)/L decrease on the respective half-lines.
    _,ell=log(bottom)
    assert 3*log(bottom)[0]>3+add
    return (1+F(7,10*bottom))**2/((1-3*ell/bottom)*(1-(3*ell-add)/bottom))

assert 42-3*log(42)[1]>29
assert 100-3*log(100)[1]>42
low=2/((1+F(2,10**12))*(F(1007,10)/(s*c)+16*C*T/s**2*ratio(42,5)/c**2))
high_diag=F(1007*100,10)/(c*f*10**21)
high=2/((1+F(2,10**12))*(high_diag+16*C*Tcap*ratio(100,8)/c**2))
assert low>F(1,15) and high>F(1,13)
print('low and high rational lower bounds, in trillionths:',int(low*10**12),int(high*10**12))
