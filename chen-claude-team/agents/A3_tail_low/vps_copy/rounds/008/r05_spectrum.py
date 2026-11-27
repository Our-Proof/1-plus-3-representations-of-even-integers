"""Exact reduced-frequency second-moment identity on a finite prime-product model."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from math import gcd,lcm,prod,isqrt
from itertools import combinations


def divisors(ps):
    return [(prod(u),(-1)**k) for k in range(len(ps)+1) for u in combinations(ps,k)]


def toy():
    z,w,s,R,B=13,6,2,45,100000
    smallest=list(range(B))
    for p in range(2,isqrt(B)+1):
        if smallest[p]==p:
            for j in range(p*p,B,p):
                if smallest[j]==j:smallest[j]=p
    omega=[0]*B
    for n in range(2,B):omega[n]=1+omega[n//smallest[n]]
    M=[m for m in range(2,B) if smallest[m]>z and omega[m]>=3 and gcd(s-m,w)==1]
    aux=[5,7,11,13]; P=prod(aux)
    ds=divisors(aux);mu=dict(ds); phi={d:prod(q-1 for q in aux if d%q==0) for d,_ in ds}
    hs={d:F(1,prod(q-2 for q in aux if d%q==0)) for d,_ in ds if d<=R}
    G=sum(hs.values()); lam={}
    for d in hs:
        gd=sum(y for j,y in hs.items() if gcd(d,j)==1 and j*d<=R)
        prod_factor=prod(F(q-1,q-2) for q in aux if d%q==0)
        lam[d]=mu[d]*int(10000*prod_factor*gd/G)
    assert lam[1]==10000
    beta=defaultdict(int)
    for d,ld in lam.items():
        for e,le in lam.items(): beta[lcm(d,e)]+=ld*le
    counts={d:Counter(n%d for n in M) for d,_ in ds}
    collision={d:sum(v*v for v in c.values()) for d,c in counts.items()}
    energy=F(0)
    H=1
    for h,_ in ds:
        if h==1: continue
        gamma=sum(F(v,q) for q,v in beta.items() if q%h==0)
        if not gamma:continue
        H=max(H,h)
        e=sum(k*mu[h//k]*collision[k] for k,_ in ds if h%k==0)-F(len(M)**2,phi[h])
        assert e>=0
        energy+=gamma*gamma*e
    U=lcm(*(phi[q] for q in beta))
    sq=0
    for a in range(P):
        N=s+w*a
        actual=sum(v*counts[q][N%q] for q,v in beta.items())
        center=len(M)*sum(v*(U//phi[q]) for q,v in beta.items() if gcd(N,q)==1)
        sq+=(U*actual-center)**2
    assert F(sq,P*U*U)==energy
    print('toy bad products, period, highest conductor, normalized exact spectral energy',len(M),P,H,energy/lam[1]**4)


def aperture(top=100000,z=3000):
    sp=list(range(top+1))
    for p in range(2,isqrt(top)+1):
        if sp[p]==p:
            for j in range(p*p,top+1,p):
                if sp[j]==j:sp[j]=p
    den=[0]*(top+1);den[1]=1
    S=10**9
    acum=S;out={}
    for n in range(2,top+1):
        p=sp[n];k=n//p
        if p<=z and gcd(p,30030)==1 and k%p and den[k]:
            den[n]=(p-2)*den[k]
            acum+=S//den[n]
        if n in (3000,5000,10000,20000,40000,100000):
            out[n]=F(acum,S)
    print('G_N directed down for the subgroup with no extra divisors through 3000',[(q,str(v)) for q,v in out.items()])
    return out


if __name__=='__main__':
    toy();aperture()
