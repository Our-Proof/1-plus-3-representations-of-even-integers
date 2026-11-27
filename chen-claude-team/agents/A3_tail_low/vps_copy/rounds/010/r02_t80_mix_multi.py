"""Several previously-certified T-reference weights, optimized jointly by a finite admissible menu."""
from fractions import Fraction as F
from bisect import bisect_left,bisect_right
from math import ceil
from pathlib import Path
from csv import DictReader
from r02_rv_audit import ld
HERE=Path(__file__).resolve().parent
A=4*10**18-2;B=401*10**16-2;den=F('42.84');R0=4755384658808120
Ts=(8,16,25,32,40,50,64)
Ls=dict(tuple(map(int,l.split())) for l in (HERE.parent/'009'/'r02_envelopes.tsv').read_text().splitlines())
assert all(t in Ls for t in Ts+(80,))
qs={t:F(t,t+2) for t in Ts+(80,)};q0=qs[8];d0=F('42.609683')
assert ld(A*q0)[1]<d0
minor=F(2,8)/ld(A*q0)[0]
up=lambda v:F(ceil(v*10**6),10**6)
lo=lambda v:F(v.numerator*10**6//v.denominator,10**6)
def g(q,t):return F(1) if t<=q else (1-t)/(1-q)
# Same .005 left grid and .001 right grid as the two-weight certificate.
right=[F(j,1000) for j in range(800,1001)]
logrh=[ld(A*t)[1] for t in right]
grid={T:[float(g(qs[T],r)*v) for r,v in zip(right,logrh)] for T in Ts+(80,)}
left=[]
for j in range(1,91):
    delta=F(j,200);t=(1-delta)*q0;l,h=ld(A*t);assert l>42
    left.append((delta,t,lo(l),up(h)))
profiles=[]
for row in DictReader((HERE/'r02_t80_prime_profiles.tsv').open(),delimiter='\t'):
    D=int(row['D']);tau,m,e=[F(row[k]) for k in ('tau','main','error')];profiles.append((D,tau,m,e,float(m),float(e)))
# For fast approximate candidate search only, construct float lower envelope of AP lines.
line0={}
for p in profiles:
    m,e=p[4:];line0[m]=min(line0.get(m,float('inf')),e)
hull=[];cuts=[]
for m,e in sorted(line0.items(),reverse=True):
    while hull:
        start=(e-hull[-1][1])/(hull[-1][0]-m)
        if start<=cuts[-1]:hull.pop();cuts.pop()
        else:break
    if not hull:start=-float('inf')
    hull.append((m,e));cuts.append(start)
U0=[]
for delta,t,lb,dl in left:
    U=[]
    for r in right:
        Y=float(B*(r-t));J=(1485/5760)*Y/float(lb);m,e=hull[bisect_right(cuts,J)-1]
        U.append(min(m*J+e,.006752538*Y+1453641748868))
    U0.append(U)

def approx(weights):
    w80=1-sum(weights.values())
    if w80<0 or weights.get(8,0)<float(minor):return -1
    mass=w80*Ls[80]+sum(v*Ls[T] for T,v in weights.items())
    vals=[w80*x for x in grid[80]]
    for T,v in weights.items():
        if v:
            for j,a in enumerate(grid[T]):vals[j]+=v*a
    # Dependence on selected grid points uses float solely for selecting candidate combo.
    start=0;prev=float(d0);debit=0;best=mass*42.84/prev
    for i,(delta,t,lb,dl) in enumerate(left):
        d=float(dl)
        while vals[start]>d:start+=1
        debit+=(prev-d)*U0[i][start];prev=d
        best=max(best,(mass*42.84-debit)/d)
    return best
# Coordinate search over finite nonnegative coefficients.  Only exact finalist evaluations matter.
weights={T:0. for T in Ts};weights[8]=.025
pool=[weights.copy()]
for step in (.005,.002,.001):
    for _ in range(2):
        for T in Ts:
            trial=[]
            for k in range(0,61):
                w=weights.copy();w[T]=k*step
                val=approx(w)
                trial.append((val,k,w))
            _,_,weights=max(trial,key=lambda r:r[0]);pool.append(weights.copy())
        print('approximate combo',weights,approx(weights),flush=True)
# Recompute all candidate winners from scratch with directed rationals.
finalists=[]
for w in sorted(pool,key=approx,reverse=True)[:4]:
    f={T:F(str(round(w[T],8))) for T in Ts};finalists.append(f)
finalists.append({T:(F(1,40) if T==8 else F(0)) for T in Ts})
best=(F(0),None);saved=[]
for w in finalists:
    w80=1-sum(w.values());assert w80>=0 and w[8]>minor
    mass=w80*Ls[80]+sum(v*Ls[T] for T,v in w.items())
    upper=[(r,(w80*g(qs[80],r)+sum(v*g(qs[T],r) for T,v in w.items()))*l) for r,l in zip(right,logrh)]
    prev=d0;debit=F(0);start=0;optimal=(mass*den/d0,None);rows=[]
    for delta,t,lb,dl in left:
        while upper[start][1]>dl:start+=1
        r=upper[start][0];Y=B*(r-t);J=F(1485,5760)*Y/lb;Jf=float(J)
        D,tau,m,e,_,_=min(profiles,key=lambda z:z[4]*Jf+z[5]);U=min(ceil(m*J+e),ceil(F('.006752538')*Y+1453641748868))
        assert dl<prev
        debit+=(prev-dl)*U;prev=dl
        v=(mass*den-debit)/dl
        rows.append((delta,t,r,lb,dl,D,tau,U))
        if v>optimal[0]:optimal=(v,(delta,r,dl,D,tau,U,debit))
    v,detail=optimal;bound=v.numerator//v.denominator
    print('exact weights',w,'T80',w80,'count floor',bound,'detail',detail,flush=True)
    if v>best[0]:best=(v,(w,w80,detail));saved=rows
v,det=best;bound=v.numerator//v.denominator
assert bound>=4791928326333699
print('best exact',det,'lower floor',bound,'gain',bound-R0,'over ideal void ceiling',bound-4756962282036834)
(HERE/'r02_t80_mix_multi.tsv').write_text('delta\tleft_ratio\tright_ratio\tlog_lower\tlog_cap\tradius\ttau\tpopulation_cap\n'+''.join('\t'.join(map(str,r))+'\n' for r in saved))
