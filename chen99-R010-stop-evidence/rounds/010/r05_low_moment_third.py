"""Improve one true double-conductor bound by selected third-prime collision energies.
The unmeasured large character blocks retain the original trivial third-role bound.
"""
from collections import Counter
from math import prod,isqrt,ceil
from fractions import Fraction as F
from functools import cache
P0=(3,5,7,11,13);aux=(17,19);Q=P0+aux;PH=5760
al,ah,bl,bh,cl,ch=5000,499992,904041,991470,996350,8019686
s=bytearray(b'\1')*(ch+1);s[:2]=b'\0\0'
for p in range(2,isqrt(ch)+1):
    if s[p]:s[p*p::p]=b'\0'*((ch-p*p)//p+1)
A=[p for p in range(al+1,ah+1) if s[p]];B=[p for p in range(bl+1,bh+1) if s[p]];C=[p for p in range(cl+1,ch+1) if s[p]]
assert (len(A),len(B),len(C))==(40869,6326,462770)
mods=[prod(p for j,p in enumerate(Q) if k>>j&1) for k in range(128)];phis=[prod(p-1 for j,p in enumerate(Q) if k>>j&1) for k in range(128)]
rr=[]
for S in (A,B):
    E=[]
    for d,f in zip(mods,phis):
        cnt=Counter(p%d for p in S);E.append(f*sum(v*v for v in cnt.values()))
    for j in range(7):
        for k in range(128):
            if k>>j&1:E[k]-=E[k^(1<<j)]
    assert min(E)>=0 and E[0]==len(S)**2
    rr.append(E)
fac=[prod(p-2 for j,p in enumerate(P0) if not(k>>j&1)) for k in range(128)]
def rt(n):
    d=isqrt(n);return d+(d*d<n)
weights=[fac[k]*rt(rr[0][k]*rr[1][k]) for k in range(128)]
old=sum(weights[32:])*len(C)
# Only measure up to 20 largest low-conductor contributions at a time.
# The precise all-nonprincipal energy is a valid upper for the primitive block.
order=sorted(range(32,128),key=lambda k:weights[k],reverse=True)
print('largest blocks d, phi, share',[(mods[k],phis[k],float(F(weights[k],sum(weights[32:])))) for k in order[:12]],flush=True)
new=old;meas=0
for k in order:
    if phis[k]>100000:continue
    if meas>=20:break
    d,f=mods[k],phis[k];S=Counter(p%d for p in C);e=f*sum(v*v for v in S.values())-len(C)**2;assert e>=0
    t=min(len(C),rt(e));new-=weights[k]*(len(C)-t);meas+=1
    print('measured d',d,'phi',f,'third relative cap',float(F(t,len(C))),'current cost',ceil(F(new,PH*288)),flush=True)
assert meas>0
print('h=323 old/new absolute deviation upper',ceil(F(old,PH*288)),ceil(F(new,PH*288)),'relative reduction',float(F(old-new,old)),flush=True)
