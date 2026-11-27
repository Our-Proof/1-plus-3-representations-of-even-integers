"""Certify the uniform Selberg envelope G_2(v)<=A(log(v)+2)."""
from array import array
from decimal import Decimal as D, getcontext
from math import isqrt, prod
getcontext().prec=45
bound=2000000
unit=1<<43
factors=array('I',[1])*((bound+1)//2)
sieve=bytearray([1])*len(factors)
for i in range(3,isqrt(bound)+1,2):
    if sieve[i//2]:
        j=i*i//2; sieve[j::i]=bytes((len(sieve)-1-j)//i+1)
for j in range(1,len(sieve)):
    if not sieve[j]: continue
    p=2*j+1
    for k in range(j,len(factors),p):
        factors[k]*=p-2
    for k in range(p*p//2,len(factors),p*p):
        factors[k]=0
primes=[p for p in range(3,1001,2) if sieve[p//2]]
assert 1000*prod((p-1)**2 for p in primes)>2*757*prod((p-1)**2-1 for p in primes)
moment=1+D('1.26')/2
for p in primes:
    r=(D(p)**(1/D(3)))+D('1e-30')
    assert r**3>p
    moment*=1+(2*r+r*r)/(p*(p-2))
assert moment<D('12.19') and moment*D('.331').exp()<D(17)
left=1; total=0; prev=-1; worst=D(0); sharper=D(0)
while left<=bound:
    right=min(bound,max(left,101*left//100))
    for k in range(prev+1,(right-1)//2+1):
        x=factors[k]
        if x: total+=(unit+x-1)//x
    prev=(right-1)//2
    excess=D(total)/unit/D('.74')-D(left).ln()+D('1e-35')
    worst=max(worst,excess)
    assert excess<2
    sharper=max(sharper,D(total)/unit/D('.757')-D(left).ln()+D('1e-35'))
    assert sharper<D('1.60')
    left=right+1
assert D('1.271')+D(20)/(D('.74')*D(bound).sqrt().sqrt())<2
assert D('1.271')+17/(D('.757')*D(125))<D('1.60')
print('worst finite excess with .74 or .757 lower constant',worst,sharper)
