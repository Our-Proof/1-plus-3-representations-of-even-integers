"""Farey spacing on conductor multiples of a fixed Selberg square divisor."""
from decimal import Decimal as D
from functools import lru_cache
from math import isqrt, prod
from r06_xi import head


@lru_cache(None)
def odd_squarefree(n):
    if n%2==0:
        return None
    v=n; factors=[]
    for p in range(3,isqrt(n)+1,2):
        if v%p==0:
            v//=p
            if v%p==0:
                return None
            factors.append(p)
    if v>1:
        factors.append(v)
    return factors


def all_divisors(n):
    return [v for v in range(1,n+1) if n%v==0]


@lru_cache(None)
def local(n):
    return prod((D(p-1)/(p-2) for p in odd_squarefree(n)),start=D(1))


@lru_cache(None)
def divisor_cost(s,j):
    K=2**(j+1)
    V=D(K).ln()
    out=D(0)
    for ds in all_divisors(s):
        for gs in all_divisors(ds):
            for gr in range(1,K//gs+1,2):
                if odd_squarefree(gr) is None:
                    continue
                penalty=D('1.60')+(V-D(gs*gr).ln())/2
                out+=local(gs)*local(gr)/gr*penalty**2
    return (V/2+D('1e-25'))*out


def paired_head(left,right,t,a='.093',b='.325',mean_gcd=False):
    L,E,t,a,b=map(D,(left,right,t,a,b)); ln2=D(2).ln()
    C=D('9.354')*((1+t)*E/(998*D(1000).ln())).exp()
    logR=t*L/2
    normal=(D(4)/9*(ln2+t*L)+8)**4/D(40320).sqrt()
    x=1-b-D('1.5')*t; y=(1-a)/2-D('1.5')*t
    X=(x*(E if x>0 else L)).exp()
    Y=D('1.001')*(y*(E if y>0 else L)).exp()
    shells=head(L,t,'1.60',True,True,by_layer=True,mean_gcd=mean_gcd)
    primes=[s for s in range(1,64,2) if odd_squarefree(s) is not None]
    weights={s:D(3)**len(odd_squarefree(s))/(s*prod(p-1 for p in odd_squarefree(s))) for s in primes}
    total=D(2)**-60
    for j,w in enumerate(shells):
        term=w*D('2.05')
        if j<9:
            assert (D(2)**(2*(j+1))*64*(-logR).exp())<D('1e-25')
            for s in primes:
                length=s*s*4**j
                crossed=((1+X*length)*(1+Y*length)).sqrt()
                special=C*divisor_cost(s,j)*crossed/(logR**2*3**(1+len(odd_squarefree(s)))*normal)
                term-=weights[s]*max(D(0),w-special)
        total+=term/D('2.05')*D(2)**(-j-1)
    return total+D('1e-34')


if __name__=='__main__':
    for L,E,t in [(450,455,'.442'),(465,475,'.444'),(480,485,'.445')]:
        old=head(L,t,'1.60',True,True)
        new=paired_head(L,E,t)
        print(L,old,new,new/old)
