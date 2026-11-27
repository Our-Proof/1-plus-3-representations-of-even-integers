"""Where the required genuine cubic refund lives, by actual conductor and leaf scales."""
from fractions import Fraction as F
from collections import defaultdict
from math import prod
from r07_joint_audit import L,factors,M
K=10**6;TS=40;TN=37;R=20000;Q=10**24
P=[p for p in L if len(factors(p))==1]
L0={d:int(K*v) for d,v in L.items()}
counts=defaultdict(int);mass=defaultdict(int);upper=defaultdict(int);by_leaf=defaultdict(int);by_p=defaultdict(int)
large=0;large_lo=0;special=0;special_lo=0;n=0
for d,g in L0.items():
    fs=factors(d)
    if len(fs)!=2:continue
    p,q=fs
    assert p<q
    A,C0,D=L0[p],L0[q],g
    for r in P:
        if r<=q:continue
        h=p*q*r
        C=L0[r];E=L0.get(p*r,0);Ff=L0.get(q*r,0);G=L0.get(h,0)
        raw=2*(A*Ff+C0*E+C*D+D*E+D*Ff+E*Ff)+2*G*(K+A+C0+C+D+E+Ff)+G*G
        num=-TN*TN*raw-2*TN*(TS-TN)*K*G
        assert num>=0
        if not num:continue
        den=K*K*TS*TS*(p-1)*(q-1)*(r-1)
        lo=Q*num//den;hi=-(-Q*num//den)
        k=(h-1)//1_000_000+1
        counts[k]+=1;mass[k]+=lo;upper[k]+=hi
        by_leaf[(r-1)//500+1]+=lo;by_p[(p-1)//20+1]+=lo
        if r>R//17:large_lo+=lo;large+=1
        if h<=R:special_lo+=lo;special+=1
        n+=1
print('positive cubic supports',n,'small h <=R',special,'large singleton leaf',large)
T=sum(mass.values());U=sum(upper.values());print('total ideal refund floor, ceil',M*T//Q,-(-M*U//Q))
print('separable large singleton ideal refund floor',M*large_lo//Q,'small h ideal floor',M*special_lo//Q)
print('conductor cutoff, cumulative count, ideal refund floor, percent')
cs=ct=0
for k in sorted(counts):
    cs+=counts[k];ct+=mass[k]
    if k<=10 or k%5==0 or k==max(counts):print(k*10**6,cs,M*ct//Q,float(F(ct,T)*100))
print('largest prime upper, ideal share cumulative')
ct=0
for key in sorted(by_leaf):
    ct+=by_leaf[key];print(key*500,float(F(ct,T)*100))
