"""Combine already-proved T8 and T80 weighted lower bounds before high-weight population caps."""
from fractions import Fraction as F
from math import ceil
from pathlib import Path
from csv import DictReader
from r02_rv_audit import ld
HERE=Path(__file__).resolve().parent
A=4*10**18-2;B=401*10**16-2;den=F('42.84');L8=4502990238633272;L80=4755384658808120
q8=F(8,10);q80=F(80,82)
up=lambda v:F(ceil(v*10**6),10**6)
lo=lambda v:F(v.numerator*10**6//v.denominator,10**6)
# Original T8 and T80 reference kernels, on the common normalized X coordinate.
def g(q,t):return F(1) if t<=q else (1-t)/(1-q)
logx0=ld(A*q8);d0=up(logx0[1]);minor=F(2,8)/logx0[0]
# Since alpha*log(x8)/(X-x8)>=1/x8, mixture g*log decreases after x8.
alphas=[F(x) for x in ('0.005868','0.006','0.007','0.008','0.009','0.010','0.0125','0.015','0.0175','0.020','0.025','0.03','0.04','0.05','0.075','0.1')]
assert min(alphas)>minor
right=[(F(j,1000),ld(A*F(j,1000))[1]) for j in range(800,1001)]
left=[]
for j in range(1,91):
    delta=F(j,200);t=(1-delta)*q8;l,h=ld(A*t);assert l>42
    left.append((delta,t,lo(l),up(h)))
profiles=[]
for row in DictReader((HERE/'r02_t80_prime_profiles.tsv').open(),delimiter='\t'):
    D=int(row['D']);tau,m,e=[F(row[k]) for k in ('tau','main','error')]
    profiles.append((D,tau,m,e,float(m),float(e)))
assert profiles
best=(F(0),None);saved=[]
for alpha in alphas:
    mass=(1-alpha)*L80+alpha*L8
    base=mass*den/d0
    best_here=(base,(F(0),0,d0,None,None,0,F(0)))
    upper=[(t,((1-alpha)*g(q80,t)+alpha*g(q8,t))*l) for t,l in right]
    prev=d0;debit=F(0);start=0;rows=[]
    for delta,t,lb,dl in left:
        assert dl<prev
        while upper[start][1]>dl:start+=1
        r=upper[start][0];assert r>=q8>t
        Y=B*(r-t);J=F(1485,5760)*Y/lb;Jf=float(J)
        # Float only selects one admissible exact profile; all evaluation below is exact.
        D,tau,m,e,_,_=min(profiles,key=lambda z:z[4]*Jf+z[5]);primecap=ceil(m*J+e)
        # Proven mixed integer bound from D=4,000,000, rounded further up here.
        roughcap=ceil(F('.006752538')*Y+1453641748868)
        U=min(primecap,roughcap)
        debit+=(prev-dl)*U;prev=dl
        S=(mass*den-debit)/dl
        rows.append((delta,t,r,lb,dl,D,tau,U))
        if S>best_here[0]:best_here=(S,(delta,r,dl,D,tau,U,debit))
    v,detail=best_here;f=v.numerator//v.denominator
    print('alpha, mixture-only count floor, with layers count floor',alpha,base.numerator//base.denominator,f,'best detail',detail,flush=True)
    if v>best[0]:best=(v,(alpha,detail));saved=rows
v,det=best;bound=v.numerator//v.denominator
print('best',det,'lower floor',bound,'gain',bound-L80,'over ideal void ceiling',bound-4756962282036834,flush=True)
assert bound>4778171561599241
(HERE/'r02_t80_mix.tsv').write_text('delta\tleft_ratio\tright_ratio\tlog_lower\tlog_cap\tradius\ttau\tpopulation_cap\n'+''.join('\t'.join(map(str,r))+'\n' for r in saved))
