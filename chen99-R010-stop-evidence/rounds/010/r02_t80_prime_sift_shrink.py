"""Conditional high-weight capacity: direct prime AP + wheel Möbius + dimension-one Selberg."""
from fractions import Fraction as F
from math import isqrt,ceil,prod
from pathlib import Path
from csv import DictReader
from functools import cache
from r02_rv_audit import ld
HERE=Path(__file__).resolve().parent
P=[p for p in range(17,5001) if all(p%d for d in range(2,isqrt(p)+1))]
# GM Corollary 1.2 (cyclotomic singleton class); all real endpoints exp(42)< x < exp(43).
pi=F('3.14159');root=F(2005000000)
a=3877000000;b=320851000
assert root*(F(43)/(8*pi)+1/(4*pi)+F(6,42))<a
assert root*(1/(2*pi)+F(3,42))*F('.694')<b
assert ld(2)[1]<F('.694') and root*root>401*10**16
ell=lambda d:(d-1).bit_length()
W=[5,7,11,13];wd=[1]
for p in W:wd += [p*d for d in wd]
assert len(wd)==16
wd=[3*d for d in wd]
K0=2*(len(wd)*a+b*sum(map(ell,wd)));K1=4*len(wd)*b
Ds=(1,17,19,23,29,31,37,43,47,53,61,73,89,107,127,149,179,223,277,331,401,499,700,1000)
# Generate eligible squarefree support exactly, with each factorization retained.
parts={1:()}
for p in P:
    if p>Ds[-1]:break
    for h,fs in list(parts.items()):
        if h*p<=Ds[-1]:parts[h*p]=fs+(p,)
profiles=[]
for D in Ds:
    G=C=T=F(0)
    for h,fs in parts.items():
        if h>D:continue
        g=F(1)/prod(F(p-2) for p in fs)
        G+=g;C+=g*h
        divisors=[(1,1)]
        for p in fs:divisors.extend([(d*p,f*(p-1)) for d,f in divisors])
        T+=g*sum(f*ell(d) for d,f in divisors)
    N=C/G;T/=G
    # Sum 32 signed wheel exclusions, two prime AP endpoints, then the full square weight.
    for k in range(20,41):
        tau=F(k,40)
        norm=1+tau*(N-1);tnorm=tau*T
        err=K0*norm*norm+K1*norm*tnorm
        # lambda^tau=1 at d=1; at d>1 shrink the exact minimizing lambda by tau.
        # Q_tau=1/G+(1-tau)^2*(1-1/G), by stationarity of exact minimum.
        main=1/G+(1-tau)**2*(1-1/G)
        profiles.append((D,tau,main,err))
    print('D, full ideal density coefficient, full endpoint charge',D,float(1/G),ceil(K0*N*N+K1*N*T),flush=True)
A=4*10**18-2;B=401*10**16-2;q=F(80,82);L=4755384658808120;den=F('42.84')
previous=F('42.808134');debit=F(0);best=(F(0),None);rows=[]
assert ld((1-F('.45'))*q*A)[0]>42 and ld(B)[1]<43
old=[]
for row in DictReader((HERE/'r02_t80_pair_sift_mixed.tsv').open(),delimiter='\t'):
    old.append(tuple(F(row[k]) for k in ('delta','epsilon','log_cap','population_cap')))
up=lambda a:F(ceil(a*10**6),10**6)
for j in range(306,451,4):
    delta=F(j,1000);eps=up(-ld((1-delta)*q)[0]/ld(A)[0]);dl=up(ld((1-delta)*q*A)[1]);Y=B*(delta*q+eps*(1-q));bt=ceil(F(2*1485,5760)*Y/ld(Y/15015)[0]);old.append((delta,eps,dl,F(bt)))
for delta,eps,dl,oldcap in old:
    # Independently bound actual left endpoint's log downward, so every layer uses its own better denominator.
    lb=F((10**6*ld((1-delta)*q*A)[0]).numerator//(10**6*ld((1-delta)*q*A)[0]).denominator,10**6)
    Y=B*(delta*q+eps*(1-q));J=F(1485,5760)*Y/lb
    D,tau,m,e=min(profiles,key=lambda z:z[2]*J+z[3]);U=min(int(oldcap),ceil(m*J+e))
    assert dl<previous
    debit+=(previous-dl)*U;previous=dl
    low=(L*den-debit)/dl
    if low>best[0]:best=(low,(delta,eps,dl,D,tau,U,debit))
    rows.append((delta,eps,dl,D,tau,U))
lo,details=best;N=lo.numerator//lo.denominator
print('best',details)
print('lower',N,'gain',N-L,'over ideal void ceiling',N-4756962282036834)
assert N>4776810883066804
(HERE/'r02_t80_prime_sift_shrink.tsv').write_text('delta\tepsilon\tlog_cap\tradius\ttau\tpopulation_cap\n'+''.join('\t'.join(map(str,r))+'\n' for r in rows))
