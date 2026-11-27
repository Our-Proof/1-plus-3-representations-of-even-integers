"""Sharp two-dimensional local sift with exact total lambda norm and wheel discrepancy 15."""
from fractions import Fraction as F
from math import isqrt,ceil
from bisect import bisect_left
from pathlib import Path
from csv import DictReader
HERE=Path(__file__).resolve().parent
P=[p for p in range(17,5001) if all(p%d for d in range(2,isqrt(p)+1))]
levels=(2000,5000,10000,20000,40000,80000,120000,200000,300000,500000,800000,1200000,1600000,2000000,3000000,4000000,6000000,8000000)
S=10**12;acc=[[0,0,0] for _ in levels]
def visit(d,mu,den,sigma,idx):
    j=bisect_left(levels,d);r=acc[j]
    r[0]+=S*mu//den;r[1]+=-(-S*mu*sigma//den);r[2]+=1
    for k in range(idx,len(P)):
        p=P[k]
        if d*p>levels[-1]:break
        visit(d*p,mu*2,den*(p-2),sigma*(p+1),k+1)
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
assert lo>4766771499608097
(HERE/'r02_t80_pair_sift_sharp.tsv').write_text('delta\tepsilon\tlog_cap\tradius\tpopulation_cap\n'+''.join('\t'.join(map(str,rec))+'\n' for rec in rows))
