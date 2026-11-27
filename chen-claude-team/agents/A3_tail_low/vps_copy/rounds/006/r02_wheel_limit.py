"""An exact-support obstruction to maximizing the CRT twist for each true factor pair."""
from math import isqrt, prod
from fractions import Fraction

r = 1_414_213_573
N = 2*r*r
H, B = 3*10**18, 401*10**16
assert all(r%d for d in range(2,isqrt(r)+1))
assert 4*10**18<N<B and isqrt(H//3000)<r
ps = [q for q in range(3,3001,2) if all(q%d for d in range(3,isqrt(q)+1,2))]
cut = prod(Fraction(q-2,q-1) for q in ps)
U1 = 33_059_070_087_347_980
print('N, only odd divisor, count of odd sieve primes:',N,r,len(ps))
print('virtual-support floor with q<=3000:',int(cut*U1)+1)
# For y=2.1e9, 20<log y<22, 8<log 3000 and log(22/8)<1.1.
assert Fraction(1001,1000)*Fraction(126,100)*(Fraction(1,20)+Fraction(11,10)) < Fraction(3,2)
assert cut>Fraction(9,100)
# For c=r, a^2<=H/r and b<=H/(3000*r). All remaining candidate triples are eligible.
loss = isqrt(H//r)*(H//(3000*r))
triples = 27_430_891_214_011_109
assert loss<33_000_000_000
print('upper on triples lost to c=r, floor with exact factor pairs and all trial primes:',loss,
      int(Fraction(9,500)*(triples-loss))+1)
