"""Ideal raw cubic population by small product cutoff; targets only, not true AP bounds."""
from fractions import Fraction as F
from math import isqrt
from bisect import bisect_right
M=10079503918050280;T=210162473306341;S=10**28
P=[p for p in range(17,5001) if all(p%q for q in range(2,isqrt(p)+1))];n=len(P)
lo=[0];hi=[0]
for p in P:lo.append(lo[-1]+S//(p-1));hi.append(hi[-1]-(-S//(p-1)))
def mass(H):
    a=b=num=0
    for i,p in enumerate(P[:-2]):
        if p*P[i+1]*P[i+2]>H:break
        for j in range(i+1,n-1):
            q=P[j]
            if p*q*P[j+1]>H:break
            k=bisect_right(P,H//(p*q))
            den=(p-1)*(q-1);num+=k-j-1
            a+=(lo[k]-hi[j+1])//den
            b+=-(-(hi[k]-lo[j+1])//den)
    return num,M*a//S,-(-M*b//S)
if __name__=='__main__':
    for H in (75_000,100_000,150_000,200_000,300_000,500_000,1_000_000,2_000_000):
        n,a,b=mass(H);print(H,n,a,b,'share required',T/a)
    a,b=50_000,300_000
    while b-a>1:
        c=(a+b)//2
        if mass(c)[1]>=T:b=c
        else:a=c
    print('first certified sufficient ideal product cutoff',b,'endpoint below',mass(a),'endpoint',mass(b))
