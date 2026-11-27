"""Rankin product cutoff for very high simultaneous hit counts, without enumeration."""
from math import isqrt,factorial,comb,prod
from fractions import Fraction as F
from r07_high_hit_count import P,B
S=10**120;T=10**24

def root4(a):return isqrt(isqrt(a))
def root(a,n):
    if n==1:return a
    if n==2:return isqrt(a)
    if n==4:return root4(a)
    raise ValueError(n)
def bound_fourth(s):
    # s is a multiple of 1/4, use rational lower p^fraction and upper B^fraction.
    m,r=divmod(s,4)
    E=[S]+[0]*12
    for p in P:
        lo=root(p**r*T**4,4) if r else T
        w=-(-S*T//(p**m*lo))
        for k in range(12,0,-1):E[k]+=-(-E[k-1]*w//S)
    hi=root(B**r*T**4,4)+1 if r else T
    return [-(-2*B**m*hi*x//(T*S)) for x in E]

assert prod(P[:11])*P[12]>B and B//prod(P[:12])+1==2
bounds={s:bound_fourth(s) for s in range(4,17)}
for k in range(8,13):
    vals=[(row[k],str(F(s,4))) for s,row in bounds.items()]
    print('k',k,'best bound, exponent',min(vals),'s=1',bounds[4][k])
if __name__=='__main__':
    from r07_cubic_count import H,e2,e3,M,L,poly,K
    for r in (1,2):
        for D in range(7,12):
            vals=[poly(r,D,k) for k in range(4)];co=[]
            while vals:co.append(vals[0]);vals=[b-a for a,b in zip(vals,vals[1:])]
            eta=max(max(0,-poly(r,D,k))/comb(k,D+1) for k in range(D+1,K+1))
            high=min(row[D+1] for row in bounds.values())
            if D==11:high=2 # only smallest 12-product; at most floor(B/h)+1=2
            extra=eta*high
            low=M*(1+co[1]*H+co[2]*e2)+extra
            need=(low-L)/(-co[3]);bill=low+M*co[3]*e3
            print('rankin r,D',r,D,'high count',high,'penalty ceil',-(-extra.numerator//extra.denominator),'need triple',need.numerator//need.denominator+1,'ratio',float(need/(M*e3)),'margin floor',(L-bill).numerator//(L-bill).denominator)
