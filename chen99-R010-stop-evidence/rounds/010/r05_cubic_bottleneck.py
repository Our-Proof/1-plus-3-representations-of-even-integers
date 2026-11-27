"""Budget and wheel-lower-bound bottlenecks for the genuine small-cubic prefix."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt,prod
M=10079503918050280;T=210162473306341
P=[p for p in range(17,150) if all(p%d for d in range(2,isqrt(p)+1))]
wheel=F(1485,5760)
pres3=F(1,2)*(1-sum(F(1,p-1) for p in (5,7,11,13)))
pres35=F(1,2)*F(3,4)*(1-sum(F(1,p-1) for p in (7,11,13)))
assert wheel==F(33,128) and pres3==F(1,5) and pres35==F(39,160)
for u in (29,47,73,97,149):
    pp=[p for p in P if p<=u]
    E=sum(F(1,(a-1)*(b-1)*(c-1)) for a,b,c in combinations(pp,3));I=M*E
    print('prefix',u,'triples',len(list(combinations(pp,3))),'ideal',I.numerator//I.denominator,'share',float(I/T))
    if u==149:
        print('minimum ideal share required',float(T/I))
        print('preserve 3 only, union-bound wheel efficiency',pres3/wheel,'ideal whole-prefix share',float(I/T*pres3/wheel))
        print('preserve 3 and 5, union-bound wheel efficiency',pres35/wheel,'ideal whole-prefix share',float(I/T*pres35/wheel))
        assert I*pres3/wheel<T<I*pres35/wheel
