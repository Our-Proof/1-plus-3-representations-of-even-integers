"""Exact check of the Selberg lcm identity at six cutoffs and three masks."""
from fractions import Fraction as Q
from math import gcd, isqrt, lcm, prod

def factors(n):
    p=2
    out=[]
    while p<=isqrt(n):
        if n%p==0:
            n//=p
            if n%p==0:
                return None
            out.append(p)
        p+=1
    if n>1:
        out.append(n)
    return tuple(out)

def check(n0, radius, z):
    prime_sets={n:factors(n) for n in range(1,radius+1) if gcd(n,2*n0)==1}
    prime_sets={n:ps for n,ps in prime_sets.items() if ps is not None and all(p<z for p in ps)}
    h={n:prod((Q(1,p-2) for p in ps),start=Q(1)) for n,ps in prime_sets.items()}
    numerators={}
    for d,ps in prime_sets.items():
        numerator=prod((Q(p-1,p-2) for p in ps),start=Q(1))*sum(
            (v for k,v in h.items() if d*k<=radius and gcd(d,k)==1),start=Q(0))
        assert numerator==prod((p-1 for p in ps),start=1)*sum(v for n,v in h.items() if n%d==0)
        numerators[d]=(-1)**len(ps)*numerator
    exact={}
    envelope={}
    for n,ps in prime_sets.items():
        for k,qs in prime_sets.items():
            m=lcm(n,k)
            exact[m]=exact.get(m,0)+numerators[n]*numerators[k]
            available=sorted(set(ps)|set(qs))
            local={1:Q(1)}
            for p in available:
                c=(p-1)*(p-3) if p in ps and p in qs else 1-p
                local.update({d*p:w*c for d,w in tuple(local.items())})
            assert sum(abs(w) for w in local.values())==prod(
                (p-2)**2 if p in ps and p in qs else p for p in available)
            for d,w in local.items():
                envelope[d]=envelope.get(d,0)+h[n]*h[k]*w
    assert exact==envelope

if __name__=='__main__':
    for n in (2,6,10):
        for r in (12,35,65):
            for z in (7,19):
                check(n,r,z)
    print('18 exact Selberg lcm expansions passed')
