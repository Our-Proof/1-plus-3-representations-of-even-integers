"""Group exact signed Selberg lcm coefficients before charging conditional AP errors."""
from fractions import Fraction as F
from math import isqrt,ceil,prod,gcd,lcm
from pathlib import Path
from csv import DictReader
from functools import cache
import sys
from r02_rv_audit import ld
HERE=Path(__file__).resolve().parent
P=[p for p in range(17,5001) if all(p%d for d in range(2,isqrt(p)+1))]
a=3877000000;b=320851000;ell=lambda d:(d-1).bit_length();wd=[3]
for p in (5,7,11,13):wd += [p*d for d in wd]
@cache
def E(h):return 2*sum(a+b*ell(h*k) for k in wd)
Ds=(1,17,19,23,29,31,37,43,47,53,61,73,89,107,127,149,179,199,223,251,277,299,331,367,401,449,499,600,700,850,1000)
parts={1:()}
for p in P:
    if p>Ds[-1]:break
    for h,fs in list(parts.items()):
        if h*p<=Ds[-1]:parts[h*p]=fs+(p,)
phi={d:prod(p-1 for p in fs) for d,fs in parts.items()}
baseg={d:F(1,prod(p-2 for p in fs)) for d,fs in parts.items()}
profiles=[]
for D in Ds:
    support=[d for d in parts if d<=D];G=sum(baseg[d] for d in support)
    # exact signed coefficients; a common denominator avoids heavy repeated fraction gcds.
    lam={d:(-1)**len(parts[d])*phi[d]/G*sum(baseg[h] for h in support if h%d==0) for d in support}
    assert lam[1]==1
    Q=lcm(*(v.denominator for v in lam.values()))
    w={d:int(v*Q) for d,v in lam.items() if d!=1}
    C={}
    l=list(w.items())
    for i,(d,v) in enumerate(l):
        for j,(e,u) in enumerate(l[:i+1]):
            h=lcm(d,e);C[h]=C.get(h,0)+(1+(i!=j))*u*v
    hs=set(C)|set(w)
    r=[(80*Q*w.get(h,0),C.get(h,0),E(h)) for h in hs]
    for k in range(20,41):
        tau=F(k,40);main=1/G+(1-tau)**2*(1-1/G)
        # Both base 1 terms contribute 80*Q*k*w; other d,e>1 terms k² C.
        numer=1600*Q*Q*E(1)+sum(abs(k*v+k*k*c)*e for v,c,e in r)
        err=F(numer,1600*Q*Q)
        profiles.append((D,tau,main,err))
    print('D, support, lcm modes, full grouped error',D,len(support),len(hs)+1,ceil(profiles[-1][3]),flush=True)
(HERE/'r02_t80_prime_profiles.tsv').write_text('D\ttau\tmain\terror\n'+''.join('\t'.join(map(str,p))+'\n' for p in profiles))
if '--profiles-only' in sys.argv:sys.exit(0)
A=4*10**18-2;B=401*10**16-2;q=F(80,82);L=4755384658808120;den=F('42.84');prev=F('42.808134');deb=F(0);best=(F(0),None);rows=[]
assert ld((1-F('.45'))*q*A)[0]>42
for row in DictReader((HERE/'r02_t80_prime_sift_shrink.tsv').open(),delimiter='\t'):
    delta,eps,dl,oldcap=[F(row[k]) for k in ('delta','epsilon','log_cap','population_cap')]
    lowlog=ld((1-delta)*q*A)[0];lb=F((10**6*lowlog).numerator//(10**6*lowlog).denominator,10**6)
    Y=B*(delta*q+eps*(1-q));J=F(1485,5760)*Y/lb
    D,tau,m,e=min(profiles,key=lambda z:z[2]*J+z[3]);U=min(int(oldcap),ceil(m*J+e))
    assert dl<prev
    deb+=(prev-dl)*U;prev=dl
    low=(L*den-deb)/dl
    if low>best[0]:best=(low,(delta,eps,dl,D,tau,U,deb))
    rows.append((delta,eps,dl,D,tau,U))
lo,t=best;N=lo.numerator//lo.denominator
print('best',t);print('lower',N,'gain',N-L,'over ideal void ceiling',N-4756962282036834)
assert N>=4778060614271673
(HERE/'r02_t80_prime_beta.tsv').write_text('delta\tepsilon\tlog_cap\tradius\ttau\tpopulation_cap\n'+''.join('\t'.join(map(str,r))+'\n' for r in rows))
