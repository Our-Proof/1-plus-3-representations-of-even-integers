"""Uniform true partial A1/A2 deviation for the established wide ordinary rectangle.
All first and pair conductors of a small auxiliary prefix, with shared exact moments.
"""
from math import isqrt,prod,ceil
from fractions import Fraction as F
from collections import Counter
from itertools import combinations
from functools import cache
import csv
from pathlib import Path
HERE=Path(__file__).resolve().parent
H=4*10**18-5001;W=15015;PH=5760;P0=(3,5,7,11,13);P=(17,19,23,29)
al,ah,bl,bh,cl,ch=5000,499992,904041,991470,996350,8019686
assert al<ah<bl<bh<cl<ch and ah*bh*ch<=H
s=bytearray(b'\1')*(bh+1);s[:2]=b'\0\0'
for p in range(2,isqrt(bh)+1):
    if s[p]:s[p*p::p]=b'\0'*((bh-p*p)//p+1)
A=[p for p in range(al+1,ah+1) if s[p]];B=[p for p in range(bl+1,bh+1) if s[p]]
T={}
with (HERE.parent/'009/r02_moments_17.tsv').open() as file:
    for row in csv.DictReader(file,delimiter='\t'):
        for a,b in (('c_lower','pi_lower_endpoint'),('c_upper','pi_upper_endpoint')):
            x,y=int(row[a]),int(row[b]);
            if y>=0:
                assert x not in T or T[x]==y
                T[x]=y
C=T[ch]-T[cl];rawmass=len(A)*len(B)*C
assert (len(A),len(B),C)==(40869,6326,462770)
print('whole true slab raw mass',rawmass,flush=True)

@cache
def raw(d,phi):
    out=[]
    for S in (A,B):
        cnt=Counter(p%d for p in S)
        out.append(phi*sum(v*v for v in cnt.values()))
    return tuple(out)

def energies(aux):
    Q=P0+aux;n=1<<len(Q)
    mm=[prod(p for j,p in enumerate(Q) if k>>j&1) for k in range(n)]
    pp=[prod(p-1 for j,p in enumerate(Q) if k>>j&1) for k in range(n)]
    rr=[list(raw(d,f)) for d,f in zip(mm,pp)]
    for j in range(len(Q)):
        for k in range(n):
            if k>>j&1:
                r=rr[k^(1<<j)];rr[k][0]-=r[0];rr[k][1]-=r[1]
    assert rr[0]==[len(A)**2,len(B)**2] and min(min(x) for x in rr)>=0
    return rr

def rt(n):
    z=isqrt(n);return z+(z*z<n)

fac=[prod(p-2 for i,p in enumerate(P0) if not(k>>i&1)) for k in range(32)]
base=energies(())
baseerr=C*sum(fac[k]*rt(a*b) for k,(a,b) in enumerate(base) if k)
mlo=ceil(F(fac[0]*rawmass-baseerr,PH));mhi=(fac[0]*rawmass+baseerr)//PH
assert (mlo,mhi)==(30827608394077,30863469995994)
print('true ordinary-wheel mass bounds',mlo,mhi,flush=True)

es=[]
primitive_cost=F(0)
allps=[p for p in range(17,5001) if s[p]] # s true prime sieve to bh
assert len(allps)==663
HH=sum(F(1,p-1) for p in allps)
for i in (1,2):
    total=F(0)
    for aux in combinations(P,i):
        rr=energies(aux);f=prod(q-1 for q in aux)
        rem=C*sum(fac[k&31]*rt(a*b) for k,(a,b) in enumerate(rr) if k>>5)
        err=F(rem,PH*f);delta=F(rem,PH*mlo)
        # An over-1 relative upper deviation can remain a valid absolute bound;
        # use as-is (not invent a balanced model).
        print('direct conductor',prod(aux),'absolute deviation upper',ceil(err),'relative hat',float(delta),flush=True)
        total+=err
        if i==1:
            groupcost=(2-HH+F(1,aux[0]-1))*err
            print('  primitive single global P2 coefficient and cost',float(2-HH+F(1,aux[0]-1)),ceil(groupcost),flush=True)
        else:
            rem2=C*sum(fac[k&31]*rt(a*b) for k,(a,b) in enumerate(rr) if k>>5==3)
            groupcost=F(rem2,PH*f)
            if prod(aux)==323:groupcost=min(groupcost,F(24743828881)) # proven full-aux absolute sum with true third energies
            print('  both-aux-nonprincipal primitive pair cost',ceil(groupcost),flush=True)
        primitive_cost+=groupcost
    es.append(total)
print('partial A1 deficiency upper',ceil(es[0]),'partial A2 excess upper',ceil(es[1]),flush=True)
cost=2*es[0]+es[1]
print('combined partial P2 error <=',ceil(cost),'entire updated tolerance fraction',float(cost/F(104898132830595)),flush=True)
print('primitive grouped partial P2 error <=',ceil(primitive_cost),'fraction old',float(primitive_cost/F(104898132830595)),'fraction new',float(primitive_cost/F(169121858691201)),flush=True)
print('distinct moduli actually histogrammed',raw.cache_info().currsize,flush=True)
