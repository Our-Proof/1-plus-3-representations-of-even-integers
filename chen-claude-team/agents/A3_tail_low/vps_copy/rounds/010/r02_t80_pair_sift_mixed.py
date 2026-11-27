"""Mixed auxiliary sieve: both p,N-p avoid r<=5000; p additionally avoids every prime r<=D."""
from fractions import Fraction as F
from math import isqrt,ceil
from bisect import bisect_left
from pathlib import Path
from csv import DictReader
HERE=Path(__file__).resolve().parent
levels=(2000,5000,10000,20000,40000,80000,120000,200000,300000,500000,800000,1200000,1600000,2000000,3000000,4000000)
Dmax=levels[-1];sieve=bytearray(Dmax+1)
for z in range(2,isqrt(Dmax)+1):
    if not sieve[z]:sieve[z*z::z]=b"\1"*((Dmax-z*z)//z+1)
P=[p for p in range(17,Dmax+1) if not sieve[p]]
S=10**12;acc=[[0,0,0] for _ in levels]
def visit(d,mu,den,sigma,idx):
    j=bisect_left(levels,d);r=acc[j]
    r[0]+=S*mu//den;r[1]+=-(-S*mu*sigma//den);r[2]+=1
    for k in range(idx,len(P)):
        p=P[k]
        if d*p>levels[-1]:break
        nu=2 if p<=5000 else 1
        visit(d*p,mu*nu,den*(p-nu),sigma*(p+1),k+1)
visit(1,1,1,1,0)
for i in range(1,len(acc)):
    for j in range(3):acc[i][j]+=acc[i-1][j]
profiles=[]
for D,(G,C,N) in zip(levels,acc):
    main=F(1485*S,30030*G);cost=F(15*C*C,G*G)
    profiles.append((D,main,cost));print('radius, support, density cap, additive cap',D,N,float(main),ceil(cost),flush=True)
# R07 finite wheel discrepancy is <15 for any fixed residue of any d coprime W.
# By Mobius inversion for the minimizing weights, sum 2^omega(d)|lambda_d|=C/G.
A=4*10**18-2;B=401*10**16-2;q=F(80,82);L=4755384658808120;den=F('42.84');previous=F('42.808134')
rows=[];debit=F(0);best=(F(0),None)
for row in DictReader((HERE/'r02_t80_pair_sift.tsv').open(),delimiter='\t'):
    delta,eps,dl,bt=[F(row[k]) for k in ('delta','epsilon','log_cap','BT_cap')]
    Y=B*(delta*q+eps*(1-q));D,a,b=min(profiles,key=lambda k:k[1]*Y+k[2]);U=min(int(bt),ceil(a*Y+b))
    assert previous>dl
    debit+=(previous-dl)*U;previous=dl
    low=(L*den-debit)/dl
    if low>best[0]:best=(low,(delta,eps,dl,D,U,debit))
    rows.append((delta,eps,dl,D,U))
a,data=best;lo=a.numerator//a.denominator
print('best delta, epsilon, log cap, chosen radius, population cap, cumulative debit',data)
print('lower',lo,'gain',lo-L,'over ideal void ceiling',lo-4756962282036834)
assert lo>4768353780689931
(HERE/'r02_t80_pair_sift_mixed.tsv').write_text('delta\tepsilon\tlog_cap\tradius\tpopulation_cap\n'+''.join('\t'.join(map(str,rec))+'\n' for rec in rows))
