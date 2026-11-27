"""Finite two-dimensional Selberg cap on high-weight T80 witness intervals."""
from fractions import Fraction as F
from math import isqrt,ceil
from bisect import bisect_left
from pathlib import Path
from csv import DictReader
from r02_rv_audit import ld
HERE=Path(__file__).resolve().parent
P=[p for p in range(17,5001) if all(p%d for d in range(2,isqrt(p)+1))]
levels=(2000,5000,10000,20000,40000,80000,120000,200000,300000,500000)
S=10**12;acc=[[0,0,0] for _ in levels]
def visit(d,mu,den,idx):
    # mu=2^omega(d), g(d)=mu/den; |lambda_d| <= d/den.
    j=bisect_left(levels,d);rec=acc[j]
    rec[0]+=S*mu//den;rec[1]+=-(-S*mu*d//den);rec[2]+=1
    for k in range(idx,len(P)):
        p=P[k]
        if d*p>levels[-1]:break
        visit(d*p,mu*2,den*(p-2),k+1)
visit(1,1,1,0)
for i in range(1,len(acc)):
    for j in range(3):acc[i][j]+=acc[i-1][j]
profiles=[]
for D,(G,U,N) in zip(levels,acc):
    main=F(1485*S,30030*G);cost=F(1485*U*U,S*S)
    # Exact local sieve main+error, with conservative +1 for every admissible CRT residue.
    profiles.append((D,main,cost));print('radius, support, density upper, additive charge upper',D,N,float(main),ceil(cost),flush=True)
A=4*10**18-2;B=401*10**16-2;q=F(80,82);L=4755384658808120;den=F('42.84');d0=F('42.808134')
rounded=lambda x:F(-(-x.numerator*10**6//x.denominator),10**6)
old=[]
with open(HERE/'r02_t80_renorm.tsv') as fi:
    for row in DictReader(fi,delimiter='\t'):
        old.append(tuple(F(row[k]) for k in ('delta','epsilon','log_cap','BT_population')))
# Reuse proven BT bounds up to .1; for larger deltas derive new bands at 0.002 steps.
for j in range(102,303,2):
    delta=F(j,1000);eps=rounded(-ld((1-delta)*q)[0]/ld(A)[0]);dl=rounded(ld((1-delta)*q*A)[1])
    Y=B*(delta*q+eps*(1-q));bt=ceil(F(2*1485,5760)*Y/ld(Y/15015)[0]);old.append((delta,eps,dl,F(bt)))
previous=d0;debit=F(0);best=(F(0),None);rows=[]
for delta,eps,dl,bt in old:
    Y=B*(delta*q+eps*(1-q))
    D,m,c=min(profiles,key=lambda row:row[1]*Y+row[2]);U=min(int(bt),ceil(m*Y+c))
    assert previous>dl
    debit+=(previous-dl)*U;previous=dl
    low=(L*den-debit)/dl
    rows.append((delta,eps,dl,bt,D,U))
    if low>best[0]:best=(low,(delta,eps,dl,bt,D,U,debit))
low,data=best;lo=low.numerator//low.denominator
print('best delta, epsilon, outside log cap, original BT, inner radius, final cap, accrued charge',data)
print('lower',lo,'gain',lo-L,'over ideal void ceiling',lo-4756962282036834)
assert lo>4762907622735997
(HERE/'r02_t80_pair_sift.tsv').write_text('delta\tepsilon\tlog_cap\tBT_cap\tradius\tSelberg_cap\n'+''.join('\t'.join(map(str,rec))+'\n' for rec in rows))
