"""Wider T=2/4 reference mixed with T80 (all weights jointly certified)."""
from fractions import Fraction as F
from math import ceil
from pathlib import Path
from csv import DictReader
from r02_rv_audit import ld
HERE=Path(__file__).resolve().parent
A=4*10**18-2;B=401*10**16-2;den=F('42.84');L80=4755384658808120;q80=F(80,82)
Ls={1:3411963070061945}
up=lambda v:F(ceil(v*10**6),10**6)
lo=lambda v:F(v.numerator*10**6//v.denominator,10**6)
def g(q,t):return F(1) if t<=q else (1-t)/(1-q)
# For endpoints with log x>=41 instead of 42, multiply prior per-mode AP error by 1.01.
pi=F('3.14159');root=F(2005000000)
assert root*(F(43)/(8*pi)+1/(4*pi)+F(6,41))<F('1.01')*3877000000
assert root*(1/(2*pi)+F(3,41))*F('.694')<F('1.01')*320851000
profiles=[]
for row in DictReader((HERE/'r02_t80_prime_profiles.tsv').open(),delimiter='\t'):
    D=int(row['D']);tau,m,e=[F(row[k]) for k in ('tau','main','error')];profiles.append((D,tau,m,e,float(m),float(e)))
@__import__('functools').cache
def loga(t):return ld(A*t)
best=(F(0),None);saved=[]
for T in (1,):
    q=F(T,T+2);lq,hq=loga(q);d0=up(hq);minor=F(2,T)/lq
    alphas=[F(x) for x in ('0.0118','0.015','0.02','0.024','0.025','0.03','0.035','0.04','0.045','0.047923','0.048','0.049','0.05','0.06','0.075','0.09','0.1','0.125','0.15','0.2') if F(x)>minor]
    # Include exact q as first right point, then .001 grid through 1.
    rs=sorted({q,*[F(j,1000) for j in range(ceil(1000*q),1001)]})
    right=[(r,loga(r)[1]) for r in rs]
    left=[]
    for j in range(1,91):
        delta=F(j,200);t=(1-delta)*q;l,h=loga(t);assert l>41
        left.append((delta,t,lo(l),up(h)))
    for alpha in alphas:
        mass=(1-alpha)*L80+alpha*Ls[T];base=mass*den/d0
        opt=(base,None);prev=d0;debit=F(0);start=0;rows=[]
        upper=[(r,((1-alpha)*g(q80,r)+alpha*g(q,r))*l) for r,l in right]
        for delta,t,lb,dl in left:
            assert dl<prev
            while upper[start][1]>dl:start+=1
            r=upper[start][0];Y=B*(r-t);J=F(1485,5760)*Y/lb;Jf=float(J)
            ef=F('1.01') if lb<=42 else F(1)
            D,tau,m,e,_,_=min(profiles,key=lambda z:z[4]*Jf+float(ef)*z[5]);U=min(ceil(m*J+ef*e),ceil(F('.006752538')*Y+1453641748868))
            debit+=(prev-dl)*U;prev=dl
            v=(mass*den-debit)/dl
            rows.append((delta,t,r,lb,dl,D,tau,ef,U))
            if v>opt[0]:opt=(v,(delta,r,dl,D,tau,ef,U,debit))
        val,details=opt
        print('T, mixture, count floor',T,alpha,val.numerator//val.denominator,details,flush=True)
        if val>best[0]:best=(val,(T,alpha,details));saved=rows
val,det=best;lower=val.numerator//val.denominator
print('best',det,'lower',lower,'gain',lower-L80,'over ideal void ceiling',lower-4756962282036834)
assert lower>4813336234953901
(HERE/'r02_short_mix_t1.tsv').write_text('delta\tleft_ratio\tright_ratio\tlog_lower\tlog_cap\tradius\ttau\tAP_error_factor\tpopulation_cap\n'+''.join('\t'.join(map(str,r))+'\n' for r in saved))
