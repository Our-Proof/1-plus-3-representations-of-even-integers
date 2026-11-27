"""Medium h=pq positive wheel kernel on the disjoint genuine R'' slab.
All energies scaled by PH and upper bounded with integer arithmetic.
"""
from r03_A12_tail_kernel import PS,PH,W,terms,kcap,wheel_max,rt
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'009'))
from r02_energy_sum import pi
from math import prod,isqrt
from itertools import combinations
from bisect import bisect_right
from fractions import Fraction as F
al,ah,bl,bh,cl,ch=5000,49942,50130,98637,98825,809729490
assert al<ah<bl<bh<cl<ch and ah*bh*ch<4*10**18-5001
flags=bytearray(b'\1')*(bh+1);flags[:2]=b'\0\0'
for p in range(2,isqrt(bh)+1):
    if flags[p]:flags[p*p::p]=b'\0'*((bh-p*p)//p+1)
a=[n for n in range(al+1,ah+1) if flags[n]];b=[n for n in range(bl+1,bh+1) if flags[n]]
NA=len(a)*len(b);LA=a[-1]*b[-1]-a[0]*b[0];LC=ch-cl
CLO=pi(ch)[0]-pi(cl)[1];NC=pi(ch)[1]-pi(cl)[0]
assert (len(a),len(b),CLO)==(4459,4321,41578064)
# BT theorem: count of primes in one reduced residue class mod m on interval
# length L>m is <=2L/(phi(m)log(L/m)). log 2 > 693/1000.
# This is a cap for all C terms separately, not independence across d.
terms2=[(d,w,prod(r-1 for r in (3,5,7,11,13) if d%r==0)) for d,w in terms]
def ccap(h,phi):
    n=LC//h+1;z=0
    for d,w,pd in terms2:
        v=wheel_max(W//d,(n+2*d-1)//(2*d))
        k=(LC//(h*d)).bit_length()-1
        if k>=1:v=min(v,2000*LC//(693*k*phi*pd))
        z+=w*v
    return z
cuts=[100001,200000,400000,600000,800000,990000,1000000]
rows=[[0]*4 for _ in range(len(cuts)-1)]
for p,q in combinations([p for p in PS if p>149],2):
    h=p*q;i=bisect_right(cuts,h)-1
    if not 0<=i<len(rows):continue
    phi=(p-1)*(q-1)
    sa=NA*kcap(LA//h+1)-1485*NA*NA//phi
    sc=NC*ccap(h,phi)-1485*CLO*CLO//phi
    old=NC*kcap(LC//h+1)-1485*CLO*CLO//phi
    assert sa>=0 and old>=sc>=0
    r=rows[i];r[0]+=1;r[1]+=sa;r[2]+=sc;r[3]+=old
budget=305551331358435
M=10004491258024397
# M_R lower only for a rough proportional budget: all AB products distinct,
# every c gives wheel-3 half? Need actual phase count to bound full wheel.
# Every c corresponds to a target phase; use AB exact min wheel populations.
# 0% admissible if N divisible by 3? Instead compute full wheel minimum using
# each wheel r excluding one unit (worst), with exact AB cyclic convolution.
print('geometry',al,ah,bl,bh,cl,ch,'NA',NA,'LA',LA,'LC',LC,'Clo hi',CLO,NC)
for i,(n,x,y,z) in enumerate(rows):
    u=(rt(x*y)+PH-1)//PH;v=(rt(x*z)+PH-1)//PH
    print('band',cuts[i],cuts[i+1],n,'primitive cap',u,'without BT',v,'saved',v-u,'fraction global',float(F(u,budget)))
