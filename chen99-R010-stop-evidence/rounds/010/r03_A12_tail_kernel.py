"""Aggregate primitive pair-tail bound by positive wheel Fourier kernel.
No prime/AP enumeration beyond tiny true A,B and the auxiliary list.
"""
from math import gcd,prod,isqrt
from itertools import combinations
from functools import lru_cache
from fractions import Fraction as F
from bisect import bisect_right
from r03_directional import P,H,ceilq
from r03_A12_centered import W,WPS,PH
A=[p for p in P if 5000<p<=30000]
B=[p for p in P if 30000<p<=50000]
K=50000;X=(H-5001)//(30000*50000)
NA=len(A)*len(B)
NC=129319868 # exact directed standard pi upper from r03_A12_mass_extended.txt
LA=A[-1]*B[-1]-A[0]*B[0]
LC=X-(K+1)
PS=[p for p in P if 17<=p<=5000]
assert (NA,len(PS),W,PH)==(4863488,663,15015,5760)
assert LA<1500000000 and LC<2666666666

# K(k) denominator PH; K_num(k)=sum_{d|W} c_d * 1_{d|k}.
terms=[]
for mask in range(1<<len(WPS)):
    d=prod(r for j,r in enumerate(WPS) if mask>>j&1)
    coef=prod((r-1 if mask>>j&1 else r-3) for j,r in enumerate(WPS))
    if coef:terms.append((d,coef))
assert sum(c for _,c in terms)==47520
K0=F(sum(c for _,c in terms),PH);assert K0==F(33,4)

@lru_cache(None)
def prefix(m):
    arr=[0]
    for i in range(2*m):
        arr.append(arr[-1]+(gcd(i,m)==1))
    return arr,arr[m]

@lru_cache(None)
def wheel_max(m,n):
    # Exact maximum count of units modulo m in any n consecutive integers.
    arr,count=prefix(m);a,b=divmod(n,m)
    return a*count+max(arr[i+b]-arr[i] for i in range(m))

@lru_cache(None)
def kcap(n,unit=True):
    # n consecutive possible integer parameter k=(y-x)/h. Since x,y odd,
    # k even. For d|k, j=k/(2d) lies in at most ceil(n/(2d)) consecutive
    # integers. Each remaining wheel r forbids one j class; CRT transforms
    # all forbidden classes to multiples of W/d's prime factors.
    if unit:
        return sum(c*wheel_max(W//d,(n+2*d-1)//(2*d)) for d,c in terms)
    return sum(c*((n+2*d-1)//(2*d)) for d,c in terms)

def rt(n):
    q=isqrt(n);return q+(q*q<n)

def upper(ksA,ksC):
    # Aggregate over h and all wheel characters in one Cauchy step; exact
    # integers then final upward sqrt/PH.
    return (rt(NA*NC*ksA*ksC)+PH-1)//PH

def main():
    # Disjoint half-open conductor bands, and overlapping tails by sums.
    cuts=[1000000,2000000,5000000,10000000,15000000,20000000,25000001]
    rows=[[0]*5 for _ in range(len(cuts)-1)]
    for p,q in combinations(PS,2):
        h=p*q;i=bisect_right(cuts,h)-1
        if i<0 or i>=len(rows):continue
        nA=LA//h+1;nC=LC//h+1
        ar,cr=kcap(nA),kcap(nC)
        aa,cc=kcap(nA,False),kcap(nC,False)
        a=rows[i];a[0]+=1;a[1]+=ar;a[2]+=cr;a[3]+=aa;a[4]+=cc
    print('NAB NC length AB C',NA,NC,LA,LC)
    print('K0',K0,'kernel terms',terms)
    total_budget=199345987191315
    for i,row in enumerate(rows):
        n,a,c,aa,cc=row;v=upper(a,c);w=upper(aa,cc);diag=upper(n*47520,n*47520)
        print('band',cuts[i],cuts[i+1],n,'kernel A/C sums',a,c,'cap',v,'parity only',w,
              'diagonal benchmark',diag,'cap/budget',float(F(v,total_budget)))
    for i in range(len(rows)):
        n=sum(r[0] for r in rows[i:])
        v=sum(upper(r[1],r[2]) for r in rows[i:]);diag=upper(n*47520,n*47520)
        print('tail',cuts[i],n,'bandwise total',v,'diagonal benchmark',diag,
              'cap/budget',float(F(v,total_budget)),'cap/diag',float(F(v,diag)))
    print('kernel caches',kcap.cache_info(),wheel_max.cache_info())

if __name__=='__main__':main()
