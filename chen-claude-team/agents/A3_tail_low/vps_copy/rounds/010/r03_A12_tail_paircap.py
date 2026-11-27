"""Sharper C-side real prime-pair capacity in weighted kernel tail."""
from math import gcd,prod
from itertools import combinations
from bisect import bisect_right
from fractions import Fraction as F
from r03_A12_tail_kernel import (A,B,NA,NC,LA,LC,K,X,PS,PH,terms,kcap,upper,rt)
from r03_directional import P

CUTS=[1000000,2000000,5000000,10000000,15000000,20000000,25000001]
# h=pq>=1e6 ensures p,q>200, so gcd(h,r)=1 for menus.
assert CUTS[0] > 53*5000
MENU=(23,29,31,37,41,43,47,53)
N=LC//CUTS[0]
prefixes=[]
for top in MENU:
    rs=[2]+[p for p in P if p<=top] # P excludes 2
    assert rs==sorted(set(rs)) and 2 in rs
    M=prod(rs);a=[0];b=[0];e=[0]
    for k in range(1,N+1):
        if k%6:
            a.append(a[-1]);b.append(b[-1]);e.append(e[-1]);continue
        kn=sum(c for d,c in terms if k%d==0)
        nus=[1 if k%r==0 else 2 for r in rs]
        dens=prod(r-n for r,n in zip(rs,nus));err=prod(1+n for n in nus)
        a.append(a[-1]+kn*dens);b.append(b[-1]+k*kn*dens);e.append(e[-1]+kn*err)
    prefixes.append((top,M,a,b,e))

def cenergy(h):
    n=LC//h
    base=NC*kcap(n+1)
    vv=[((LC+1)*a[n]-h*b[n]+M-1)//M + e[n] for _,M,a,b,e in prefixes]
    best=min(vv)
    z=47520*NC+2*best
    return min(base,z),base

def main():
    rows=[[0]*5 for _ in range(len(CUTS)-1)]
    for p,q in combinations(PS,2):
        h=p*q;i=bisect_right(CUTS,h)-1
        if i<0 or i>=len(rows):continue
        a=NA*kcap(LA//h+1);c,old=cenergy(h)
        row=rows[i];row[0]+=1;row[1]+=a;row[2]+=c;row[3]+=old
        row[4]+=c<old
    budget=305551331358435
    for i,(n,a,c,old,improved) in enumerate(rows):
        v=(rt(a*c)+PH-1)//PH;orig=(rt(a*old)+PH-1)//PH
        print('band',CUTS[i],CUTS[i+1],n,'C-improved',improved,'energy A,C,oldC',a,c,old,'cap',v,'old',orig,'fraction new budget',float(F(v,budget)))
    for i in range(len(rows)):
        v=sum((rt(a*c)+PH-1)//PH for _,a,c,_,_ in rows[i:])
        old=sum((rt(a*c0)+PH-1)//PH for _,a,_,c0,_ in rows[i:])
        print('tail',CUTS[i],'new cap',v,'old cap',old,'saving',old-v,'fraction new budget',float(F(v,budget)))
if __name__=='__main__':main()
