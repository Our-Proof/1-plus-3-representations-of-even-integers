"""Exact rational lower bounds for the half-weighted middle-prime cutoff."""
from fractions import Fraction as F

L0, L1 = 500, 505
a, b, t = F(93,1000), F(3277,10000), F(4468,10000)
delta = F(1,1000)
H32 = sum(F(1,j) for j in range(1,33))
assert 1-(32+H32)/L0 > F(927,1000)
assert 1-H32/L0 > F(99,100)
coefficient = F(159,100)-F(999,1000)*(F(3,2)-F(1,33)-F(1,34))
assert coefficient < F(152,1000)
assert F(999,4000)-F(1256,1000)/8**4/(1-F(21,10)/150) > F(249,1000)
assert (1-3*b)*L0/2 > F(21,10) # log 8 < 2.1
part = F(0)
for n in range(16):
    u, v = a+(b-a)*n/16, a+(b-a)*(n+1)/16
    h = (v-u)/(v+u)
    log_lower = 2*sum(h**j/j for j in range(1,22,2))
    part += 4*(log_lower-F(2,L0**2))/(1-u)**2
assert part > F(763444,100000)
raw = F(99,100)*F(499,1000)*F(249,1000)/(1+delta)**3*part
for right in (500,505):
    normal = F(1781072,1000000)*raw/(t+2*F(126,100)/right)/right
    print(right, 'normalized saving >', (normal*10**10).__floor__()/10**10)
print('moment coefficient <',float(coefficient),'16-bin lower',float(part),'raw multiple',float(raw))
