"""Certified lower bound against the 07 c=3/20 CRT law for *any* real radius-20k Selberg weights."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import sys,json
from math import prod
from bisect import bisect_right
S=10**22;K=10**7;R=int(sys.argv[1]) if len(sys.argv)>1 else 20000
P=[p for p in range(17,5001) if all(p%d for d in range(2,isqrt(p)+1))]
n=len(P);d=[p-1 for p in P];x=[F(1,v) for v in d];c=F(3,20)
H=sum(x);H2=sum(t*t for t in x);H3=sum(t*t*t for t in x)
e2=(H*H-H2)/2;e3=(H**3-3*H*H2+2*H3)/6
ceil=lambda a,b:-(-a//b)
def interval(t):return t.numerator*S//t.denominator,ceil(t.numerator*S,t.denominator)
Hl,Hu=interval(H);xl=[S//v for v in d];xu=[ceil(S,v) for v in d]
sl=[0]*(n+1);su=[0]*(n+1)
for i in range(n-1,-1,-1):sl[i]=sl[i+1]+xl[i];su[i]=su[i+1]+xu[i]
# Retained exact states: zero and all single-hit states.
p0=1-H+e2-c*e3
wl,wu=zip(*(interval(v*(1-H+v+c*(e2-v*(H-v)))) for v in x));assert min(wl)>0
Cl,Cu=interval(p0);Cl+=sum(wl);Cu+=sum(wu)
bl=list(wl);bu=list(wu);offl=[[0]*n for _ in range(n)];offu=[[0]*n for _ in range(n)]
# z_ij = exact pair-only mass; t_ij = total mass of triple-only states which both contain i,j and have no supported pair.
# Radius support pair iff p_i*p_j<=R, and a triple with no supported pairs has no composite weight.
cut=[bisect_right(P,R//p) for p in P]
def zbox(i,j):
    den=20*d[i]*d[j]
    return (20*S-3*(Hu-xl[i]-xl[j]))//den,ceil(20*S-3*(Hl-xu[i]-xu[j]),den)
for i in range(n):
    k=cut[i]
    for j in range(max(i+1,k),n):
        zl,zu=zbox(i,j)
        lo=sl[k]-xu[j]-(xu[i] if i>=k else 0)
        hi=su[k]-xl[j]-(xl[i] if i>=k else 0)
        tl=max(0,3*lo//(20*d[i]*d[j]));tu=ceil(3*hi,20*d[i]*d[j])
        assert zl>=0 and tl<=tu
        # Each empty-pair triple contributes to three edge counts and two edges at each vertex.
        Cl+=zl+tl//3;Cu+=zu+ceil(tu,3)
        for v in (i,j):bl[v]+=zl+tl//2;bu[v]+=zu+ceil(tu,2)
        offl[i][j]=offl[j][i]=zl+tl;offu[i][j]=offu[j][i]=zu+tu
# Q diagonal initially equals the linear vector b: both equal incidence sums.
dl=bl[:];du=bu[:]
# Retain supported pair-only states together with triples having *exactly that* supported pair.
# v_e=1+lambda_i+lambda_j+lambda_ij is arbitrary. Minimizing z_e v_e² + sum_k t*x_k(v_e+lambda_k)²
# gives t*sum x_k lambda_k² -(t sum x_k lambda_k)^2/(z_e+t sum x_k), where k>=cut_i.
A1l=[0]*(n+1);A1u=A1l.copy();A2l=A1l.copy();A2u=A1l.copy();edges=0
for i in range(n):
    k=cut[i]
    for j in range(i+1,k):
        edges+=1;zl,zu=zbox(i,j);den=20*d[i]*d[j]
        tbase_l=3*S//den;tbase_u=ceil(3*S,den)
        Tl=3*sl[k]//den;Tu=ceil(3*su[k],den)
        assert zl+Tl>0
        # S*tbase²/(z_e+T_e) = 9*S²/(den²*(z_e+T_e)*S).
        A1l[k]+=tbase_l;A1u[k]+=tbase_u
        A2l[k]+=9*S*S//(den*den*(zu+Tu));A2u[k]+=ceil(9*S*S,den*den*(zl+Tl))
for k in range(1,n):
    A1l[k]+=A1l[k-1];A1u[k]+=A1u[k-1];A2l[k]+=A2l[k-1];A2u[k]+=A2u[k-1]
for i in range(n):
    dl[i]+=A1l[i]//d[i]-ceil(A2u[i],d[i]**2)
    du[i]+=ceil(A1u[i],d[i])-A2l[i]//d[i]**2
    for j in range(i+1,n):
        a=-ceil(A2u[i],d[i]*d[j]);b=-(A2l[i]//(d[i]*d[j]))
        offl[i][j]+=a;offl[j][i]+=a;offu[i][j]+=b;offu[j][i]+=b
print('radius, primes, supported pairs',R,n,edges,flush=True)
# Independently count all eligible short squarefree support, so every smaller
# auxiliary sieve denominator (including one redesigned at this R) stays bounded.
assert R*R<prod(P[:7])
phi={1:1};pset=set(P)
for p in P:
    for q,ph in list(phi.items()):
        if q*p<=R:phi[q*p]=ph*(p-1)
Gfull=F(sum(ceil(S,f) for f in phi.values()),S)
here=Path(__file__).resolve().parent
Gstar=max(Gfull,max(F(z['G_lo'],z['scale']) for z in json.loads((here/'r02_inner.json').read_text())))
ratio=min(sum(F(v[0],z['Q']) for v in z['bins'].values())/z['J'] for path in here.glob('r02_factor_cap*.json') for z in [json.loads(path.read_text())])
capacity=F(1485,30030)*min(1,ratio)/Gstar
model=F(10079503918050280,401*10**16)*prod(F(p,p-2) for p in P[:6])
assert capacity>model
print('Gfull upper, model density upper, stored capacities lower',float(Gfull),float(model),float(capacity),flush=True)
# Any approximate trial vector is safe: directed residual audit below certifies lower bound independent of convergence.
A=[[(a+b)/(2*S) for a,b in zip(lr,ur)] for lr,ur in zip(offl,offu)]
b=[(l+u)/(2*S) for l,u in zip(bl,bu)];diag=[(l+u)/(2*S) for l,u in zip(dl,du)]
v=[-.5]*n
for _ in range(15):
    for i in range(n):v[i]=-(b[i]+sum(a*x for a,x in zip(A[i],v)))/diag[i]
v=[round(a*K) for a in v];assert max(v)<0
Path(__file__).with_name("r02_robust_trial.tsv" if R==20000 else f"r02_robust_trial_{R}.tsv").write_text("prime	lambda_numerator	denominator\n"+"".join(f"{p}\t{a}\t{K}\n" for p,a in zip(P,v)))
# Evaluate C+2b⋅v+v^T Q v downward at exact rational vector v/K.
obj=Cl*K*K;rl=[bl[i]*K+du[i]*v[i] for i in range(n)];ru=[bu[i]*K+dl[i]*v[i] for i in range(n)]
for i in range(n):
    obj+=2*bu[i]*v[i]*K+dl[i]*v[i]**2
    for j in range(i+1,n):
        obj+=2*offl[i][j]*v[i]*v[j]
        rl[i]+=offu[i][j]*v[j];ru[i]+=offl[i][j]*v[j]
        rl[j]+=offu[i][j]*v[i];ru[j]+=offl[i][j]*v[i]
assert all(a<=b for a,b in zip(rl,ru))
# Q >= diag(w_i) by positive square terms and Schur complement; hence minimum >= F(v)-sum r_i²/w_i.
loss=sum(ceil(max(abs(a),abs(b))**2,K*K*w) for a,b,w in zip(rl,ru,wl))
value=F(obj,S*K*K)-F(loss,S)
M=10079503918050280;L=4755384658808120
assert value*M>L
print('trial objective lower',float(F(obj,S*K*K)))
print('all-real-weight residual loss upper',float(F(loss,S)))
print('minimum lower fraction',float(value),'target',float(F(L,M)))
print('bill floor',value.numerator*M//value.denominator,'excess floor',(value*M-L).numerator//(value*M-L).denominator)
# Independently validate exact ideal first/second rank-one-only optimal weight obstruction.
primeonly=F(M,1)/(1+sum(F(1,p-2) for p in P))
print('prime-only ideal optimum bill floor',primeonly.numerator//primeonly.denominator,'excess floor',(primeonly-L).numerator//(primeonly-L).denominator)
