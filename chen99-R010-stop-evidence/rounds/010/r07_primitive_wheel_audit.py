"""Independent exact recheck of primitive candidate bounds for the signed fixed CRT construction."""
from fractions import Fraction as F
from math import gcd,isqrt,prod
from functools import cache
from itertools import combinations
K=919522;Z=227;H=4*10**18

def isprime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
# Wheel 35: direct unordered forbidden pairs, not the production translation table.
mn=[35]*36;mx=[0]*36
for a,b in combinations(range(5),2):
    for c,d in combinations(range(7),2):
        seq=[int(k%5 not in (a,b) and k%7 not in (c,d)) for k in range(35)]*2
        for i in range(35):
            t=0
            for j in range(36):
                mn[j]=min(mn[j],t);mx[j]=max(mx[j],t)
                if j<35:t+=seq[i+j]
assert mn[-1]==mx[-1]==15
# Independent discrepancy from positions of upward jumps, rather than full prefix scan.
w=5005;mass=1485;units=[p for p in range(w) if gcd(p,w)==1];unitset=set(units)
error=0
for d in units:
    if 2*d>w:break
    hit=[k for k in units if (k-d)%w in unitset];assert len(hit)==mass
    lo=hi=0
    for i,k in enumerate(hit):
        lo=min(lo,w*i-mass*k);hi=max(hi,w*(i+1)-mass*(k+1))
    error=max(error,hi-lo)
assert error==70510
print('independent exact discrepancy',w,mass,error,flush=True)
P=[p for p in range(11,Z+1) if isprime(p)]
@cache
def bd(n,j):
    if j==0:
        a,b=divmod(n,35);return 15*a+mn[b],15*a+mx[b]
    p=P[j-1];a,b=divmod(n,p);old=bd(n,j-1);v=bd(a,j-1);v1=bd(a+1,j-1)
    opts=[]
    if p-b>=2:opts.append((2*v[0],2*v[1]))
    if b>=2:opts.append((2*v1[0],2*v1[1]))
    if b and b<p:opts.append((v[0]+v1[0],v[1]+v1[1]))
    lo=max(0,old[0]-max(x[1] for x in opts));hi=old[1]-min(x[0] for x in opts)
    if p==13:lo=max(lo,-(-(n*mass-error)//w));hi=min(hi,(n*mass+error)//w)
    return lo,hi

def finite(length,bits):
    n=1;loss=0;used=[]
    for p in range(Z+2,4*bits,2):
        if not isprime(p):continue
        if n*p>=1<<bits:break
        n*=p;used.append(p);loss+=bd(-(-length//p),len(P))[1]
    lo=bd(length,len(P))[0];return len(used),lo,loss,lo-loss,p
ends=[]
for i,j in [(21,13),(21,14),(22,14),(23,14)]:
    b,c=2**i,3**j;x,y=b**3-1,(c-1)**3-1;m=K*b*c
    assert min(x,y)-2>=m;ends.append((m+5,x+y-m+1))
assert ends[0][0]<=H and all(a[1]+1>=b[0] for a,b in zip(ends,ends[1:])) and ends[-1][1]>=(6*K+8)**3
assert (6*1500000+8)**3 <= 1<<70 and (6*10**8+8)**3 <= 1<<130
for length,bits,want in [(K,70,1088),(1500000,130,6125),(10**8,600,3336597)]:
    row=finite(length,bits);assert row[3]==want;print('case',length,bits,row,flush=True)
# Large N: d small primes, CRT expansion error, factor inequality, density main/error.
small=[p for p in range(5,Z+1) if isprime(p)];d=len(small);den=prod(F(p-2,p) for p in small);err=3**d;r=next(p for p in range(Z+1,2*Z) if isprime(p))
assert (2*r)**7<=r*(r-1)**7
assert (1<<(600*4))*den.numerator**21 >= (14*err*den.denominator)**21
print('large bound d, first excluded r, density, error, remaining minimum',d,r,float(den),err,err)
