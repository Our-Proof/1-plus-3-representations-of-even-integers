"""Exact finite test of the signed lcm certificate with and without a prime cutoff."""
from fractions import Fraction as F
from math import gcd, lcm, prod
R=100
def primes(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,p))]
P=primes(R)
def rad(n):return [p for p in P if n%p==0]
def row(N,z):
    out={}
    for m in range(1,R+1):
        fac=rad(m)
        if gcd(m,2*N)!=1 or prod(fac)!=m or max(fac,default=1)>=z:continue
        out[m]=prod((F(1,p-2) for p in fac),start=F(1))
    def get(d):
        if d not in out:return F(0)
        return prod((F(p-1,p-2) for p in rad(d)),start=F(1))*sum(v for n,v in out.items() if gcd(d,n)==1 and n*d<=R)
    return {d:get(d) for d in out}
def certify(N,z):
    sub=row(N,z);big=row(N,R+1)
    coeff={}
    for d,x in sub.items():
        for e,y in sub.items():
            q=lcm(d,e)
            coeff[q]=coeff.get(q,0)+(-1)**(len(rad(d))+len(rad(e)))*x*y
    exact=sum(abs(v) for v in coeff.values())
    def cap(w):
        return sum(w.values())**2-2*sum(v for d,v in w.items() if d%3==0)**2
    assert all(sub[d]>=sub.get(3*d,0) for d in sub if d%3)
    assert exact <= cap(sub) <= cap(big) <=sum(big.values())**2
    T3=sum(prod((1+F(2,p-2) for p in rad(n)),start=F(1)) for n in range(1,R//3+1) if gcd(n,6*N)==1 and prod(rad(n))==n)
    if N%3: assert sum(v for d,v in big.items() if d%3==0)==2*T3
    return exact,cap(sub),cap(big)
for N in (2,10,14,22,30,42):
    for z in (5,11,19,101):
        a,b,c=certify(N,z)
print('24 exact lcm tests; R=100, N=10, z=19:',*(str(v) for v in certify(10,19)))
for N,z in ((2,19),(10,23),(14,31),(30,101)):
    weights={n:prod((F(p,p-2) for p in rad(n)),start=F(1)) for n in row(N,z)}
    triangle=F(0); two_events=F(0)
    for n,fn in weights.items():
        for m,fm in weights.items():
            common=rad(gcd(m,n))
            triangle+=fn*fm*prod(((1-F(2,p))**2 for p in common),start=F(1))
            losses=[1-(1-F(2,p))**2 for p in (3,5,7) if p in common]
            two_events+=fn*fm*(1-sum(losses)+sum(u*v for j,u in enumerate(losses) for v in losses[:j]))
    assert certify(N,z)[0]<=triangle<=two_events<=sum(weights.values())**2
print('Four further rational full-prime cancellations and two-event upper bounds passed.')
