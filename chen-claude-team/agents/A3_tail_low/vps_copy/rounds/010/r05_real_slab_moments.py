"""Large union of original rectangles: exact first-two-factor moments, arbitrary true c-list.
The c prime count is read from the original already-verified integer endpoint table.
"""
from fractions import Fraction as F
from math import isqrt,prod,ceil
from bisect import bisect_right
from array import array
from collections import Counter
H=4*10**18-5001;Z=5000;W=15015;PH=5760;R=5000
P0=(3,5,7,11,13)

def grid(top,d):
    u=[Z]
    while u[-1]<top:u.append(min(top,u[-1]+max(1,u[-1]//d)))
    return u

def icbrt(n):
    a=0;b=1<<((n.bit_length()+2)//3)
    while b-a>1:
        c=(a+b)//2
        if c**3<=n:a=c
        else:b=c
    return a
# Original r02 lower geometry: db=32, dc=128, da=512, a endpoints union with b grid.
maxA=icbrt(H);maxB=isqrt(H//(Z+1));top=H//(Z+1)**2
be=grid(maxB,32);ce=grid(top,128);ae=sorted(set(grid(maxA,512)+[t for t in be if t<=maxA]))
# Choose the c bin containing 1.6e6 and the last b bin with upper endpoint <= c_lower.
from bisect import bisect_left
bl=be[bisect_left(be,900000)];bh=be[bisect_right(be,1000000)-1]
ah=ae[bisect_right(ae,500000)-1]
cl=ce[bisect_left(ce,bh)];ch=ce[bisect_right(ce,H//(ah*bh))-1]
assert Z<ah<=bl<bh<=cl<ch and ah*bh*ch<=H
# Strict lower rectangle is included in the exact lower geometry. For any N in original
# window, all three factors exceed Z and p=N-abc > Z; ordering is automatic.
assert 4*10**18-ah*bh*ch>=Z+1
limit=bh
flags=bytearray(b'\x01')*(limit+1);flags[:2]=b'\0\0'
for p in range(2,isqrt(limit)+1):
    if flags[p]:flags[p*p::p]=b'\0'*((limit-p*p)//p+1)
primes=[p for p in range(Z+1,limit+1) if flags[p]]
S=[primes[:bisect_right(primes,ah)],primes[bisect_right(primes,bl):bisect_right(primes,bh)]]
import csv
from pathlib import Path
T={}
with open(Path(__file__).resolve().parents[1]/"009/r02_moments_17.tsv") as file:
    for row in csv.DictReader(file,delimiter="\t"):
        for endpoint,pi in (("c_lower","pi_lower_endpoint"),("c_upper","pi_upper_endpoint")):
            x,n=int(row[endpoint]),int(row[pi]);
            if n>=0:
                assert x not in T or T[x]==n
                T[x]=n
assert cl in T and ch in T and T[ch]>T[cl]
na,nb=map(len,S);nc=T[ch]-T[cl];mass=na*nb*nc
assert min(na,nb,nc)>0
print('geometry',Z,ah,bl,bh,cl,ch,'prime counts',na,nb,nc,'ordered triple mass',mass,flush=True)

def energies(q):
    Q=P0 if q==1 else P0+(q,)
    k=len(Q);mods=[prod(p for i,p in enumerate(Q) if m>>i&1) for m in range(1<<k)]
    phi=[prod(p-1 for i,p in enumerate(Q) if m>>i&1) for m in range(1<<k)]
    E=[]
    for ps in S:
        es=[]
        for d,f in zip(mods,phi):
            cnt=Counter(p%d for p in ps);es.append(f*sum(v*v for v in cnt.values()))
        # Exact primitive multiplicative-character energies by subset Mobius inversion.
        for i in range(k):
            for m in range(1<<k):
                if m>>i&1:es[m]-=es[m^(1<<i)]
        assert min(es)>=0 and es[0]==len(ps)**2
        E.append(es)
    return E

def rt(n):return isqrt(n)+(isqrt(n)**2<n)

def triple_bound(E,m):
    a,b=(es[m] for es in E)
    # C is the actual prime subset in the declared interval; each character sum
    # is at most its exact archived prime count; no C-list enumeration.
    return rt(a*b)*nc

fac=[prod(p-2 for i,p in enumerate(P0) if not(m>>i&1)) for m in range(32)]
E=energies(1);base_err=sum(fac[m]*triple_bound(E,m) for m in range(1,32))
mlo=max(0,ceil(F(fac[0]*mass-base_err,PH)))
mhi=min(mass,(fac[0]*mass+base_err)//PH)
assert mlo>0
print('true ordinary-wheel population uniform in N',mlo,mhi,'base discrepancy relative to raw mass',float(F(base_err,PH*mass)),flush=True)
# Selberg weights for R=5000: only q=prime has beta_q=(1+lambda_q)^2-1.
# Independently reconstruct lambda for all support divisors via the archived definition.
spf=list(range(R+1))
for p in range(2,isqrt(R)+1):
    if spf[p]==p:
        for n in range(p*p,R+1,p):
            if spf[n]==n:spf[n]=p
from math import gcd
den={1:1};phi={1:1};mi={1:1};ds=[1]
for d in range(2,R+1):
    p=spf[d];e=d//p
    if p>=17 and e in den and e%p:
        den[d]=den[e]*(p-2);phi[d]=phi[e]*(p-1);mi[d]=-mi[e];ds.append(d)
wt={d:10**12//den[d] for d in ds};G=sum(wt.values());lam={}
for d in ds:
    g=sum(wt[e] for e in ds[:bisect_right(ds,R//d)] if gcd(e,d)==1)
    lam[d]=F(mi[d]*(10**6*phi[d]*g//(den[d]*G)),10**6)
assert len(lam)==945 and lam[1]==1
budget=273951921758885
paid=F(0)
for q in (17,19,23,29):
    E=energies(q)
    # Strip principal q-character: residual Fourier coefficients from q-supported blocks.
    eq=sum(fac[m]*triple_bound(E,m+32) for m in range(32))
    error=F(eq,PH*(q-1));delta=F(eq,PH*mlo)
    ecap=delta**2
    beta=(1+lam[q])**2-1
    cost=abs(beta)*error
    paid+=cost
    # Ordered pairs of genuinely wheel-allowed triple products colliding modulo q:
    # q-1 times sum hit_count^2 - m_R^2 <= (m_R*delta)^2.
    print('q',q,'pointwise deviation <=',ceil(error),'relative delta <=',float(delta),
          'normalized E <=',float(ecap),'dual (phi-1)E <=',float((q-2)*ecap),
          'beta',str(beta),'absolute Selberg cost <=',ceil(cost),flush=True)
print('four actual lcm-conductor terms paid for this genuine slab',ceil(paid),
      'fraction of whole ideal surplus',float(paid/budget),flush=True)
