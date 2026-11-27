"""Rational guards for the reciprocal-prime and triangle error on S >= 246."""
from fractions import Fraction as Q

A, B = Q('.093'), Q('.326')
S = Q(246)


def exp_lower(x):
    term = total = Q(1)
    for k in range(1, 100):
        term *= x/k
        total += term
    return total


def endpoint_cap(l):
    return (3*l+6)/(8*Q('3.14159')*exp_lower(l/2))


# D(l)=(3l+6)exp(-l/2)/(8pi) decreases here. For any c >= A and
# 0 <= t <= .005, S^2 D(cS-t) decreases since 2/S+c/(cS-t+2)-c/2 < 0.
assert 3/S < A/2
assert (1-A-B)/B < exp_lower(Q('.65')*(1-A))
assert (1-A-B)/B < exp_lower(Q('.6'))
assert (1/(3*A)) < exp_lower(Q('1.4')-2/S**2)
outer = S**2*endpoint_cap(A*S)
triangle = Q('.65')*outer+Q('4.3')*S**2*endpoint_cap(B*S-Q('.005'))
assert outer < Q('1.935') < 2
assert triangle < Q('1.258') < 2
print('at S=246 and thereafter, S^2 D(aS)<1.935; weighted triangle <1.258')

# For S in [179,246] split any interval at 2^63 < 10^19. On the
# lower side use -1.95 sqrt(t) <= theta(t)-t <= 0. The signed
# finite interval integral leaves at most 3.9(1+1/l) exp(-l/2)/l.
# On the upper side the starting log is >=63 log(2)>43.
low = Q(179)
l = A*low
assert exp_lower(l) > 1423
assert 2**63 < 10**19
# log(2) > 2/3 + 2/(3*27) from the atanh series.
assert 63*(Q(2,3)+Q(2,81)) > 43
finite = Q('3.9')*(1+1/l)/(l*exp_lower(l/2))
# S^2 times the finite term is proportional to
# (S + 1/A) exp(-A*S/2), decreasing in this range.
assert A*low > 2
assert low**2*finite + S**2*endpoint_cap(Q(43)) < Q('1.933')
print('for 179 <= S <= 246, mixed reciprocal-prime cap < 1.933/S^2')
