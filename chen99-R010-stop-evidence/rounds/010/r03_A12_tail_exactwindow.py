"""Simultaneous positive-kernel window max (no separate divisor maxima)."""
from math import gcd,prod
from itertools import combinations
from bisect import bisect_right
from fractions import Fraction as F
from r03_A12_tail_kernel import NA,NC,LA,LC,PS,PH,W,terms,kcap,rt
from r03_A12_tail_primitive import CLO,ML,M,BUDGET
CUTS=[10000000,15000000,20000000,25000001]
JMAX=(LC//CUTS[0]+6)//6+1
MOD=W//3
# K(6j) numerator; j constrained to a short consecutive interval containing zero.
KN=[sum(c for d,c in terms if (6*j)%d==0) for j in range(-JMAX,JMAX+1)]
MX=[0]*(JMAX+1)
for t in range(MOD):
    if gcd(t,MOD)!=1:continue
    pref=[0]
    for j,k in zip(range(-JMAX,JMAX+1),KN):
        pref.append(pref[-1]+(k if gcd(t+j,MOD)==1 else 0))
    for m in range(1,JMAX+1):
        # All windows of length m containing j=0; any actual shorter one
        # can be extended to this length, and weights are nonnegative.
        v=max(pref[JMAX-a+m]-pref[JMAX-a] for a in range(m))
        if v>MX[m]:MX[m]=v
assert MX[1]==47520 and all(MX[i]<=MX[i+1] for i in range(1,JMAX))

def kcap2(n):
    m=(n+5)//6
    assert m<=JMAX
    return min(kcap(n),MX[m])

def main():
    print('JMAX exact max kernel',JMAX,MX)
    rows=[[0]*5 for _ in range(len(CUTS)-1)]
    for p,q in combinations(PS,2):
        h=p*q;i=bisect_right(CUTS,h)-1
        if i<0 or i>=len(rows):continue
        phi=(p-1)*(q-1);na=LA//h+1;nc=LC//h+1
        ap=1485*NA*NA//phi;cp=1485*CLO*CLO//phi
        a=NA*kcap2(na)-ap;c=NC*kcap2(nc)-cp
        ao=NA*kcap(na)-ap;co=NC*kcap(nc)-cp
        assert 0<=a<=ao and 0<=c<=co
        row=rows[i];row[0]+=1;row[1]+=a;row[2]+=c;row[3]+=ao;row[4]+=co
    local=F(BUDGET*ML,M)
    for i,(n,a,c,ao,co) in enumerate(rows):
        v=(rt(a*c)+PH-1)//PH;orig=(rt(ao*co)+PH-1)//PH
        print('band',CUTS[i],CUTS[i+1],n,'new',v,'old',orig,'saving',orig-v)
    for i in range(len(rows)):
        v=sum((rt(a*c)+PH-1)//PH for _,a,c,_,_ in rows[i:])
        orig=sum((rt(a*c)+PH-1)//PH for _,_,_,a,c in rows[i:])
        print('tail',CUTS[i],'new',v,'old',orig,'saving',orig-v,'box budget factor',float(v/local))

if __name__=='__main__':main()
