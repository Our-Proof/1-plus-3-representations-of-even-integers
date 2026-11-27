"""Independent prime-rank, taper and four-factor audit of the second 210 window."""
from bisect import bisect_right
from fractions import Fraction as Q
from functools import lru_cache
from itertools import accumulate
from math import isqrt, gcd
from pathlib import Path
import json, sys

cfg=json.loads(Path(sys.argv[1]).read_text())
z=cfg['z']; B=int(cfg['B']); A=int(cfg['A'])
e=cfg['e']; upper=cfg['pi']; right=cfg['right']; bmax=cfg['maxb']
assert A==401*10**16 and B==402*10**16 and z==40000
sieve=bytearray([1])*(bmax+1)
sieve[:2]=bytes(2)
for p in range(2,isqrt(bmax)+1):
    if sieve[p]:sieve[p*p::p]=bytes((bmax-p*p)//p+1)
ps=[n for n,v in enumerate(sieve) if v]
wheel=30030
coprime=[0]+list(accumulate(gcd(n,wheel)==1 for n in range(1,wheel+1)))

@lru_cache(100000)
def phi(n,k):
    if k==6:return n//wheel*coprime[-1]+coprime[n%wheel]
    if k==0:return n
    if n<ps[k-1]:return int(n>0)
    if n<ps[k]**2 and n<=bmax:return bisect_right(ps,n)-k+1
    return phi(n,k-1)-phi(n//ps[k-1],k-1)

@lru_cache(50000)
def pi(n):
    if n<=bmax:return bisect_right(ps,n)
    a=pi(isqrt(isqrt(n)))
    b=pi(isqrt(n))
    croot=int(n**(1/3))
    while (croot+1)**3<=n:croot+=1
    while croot**3>n:croot-=1
    c=pi(croot)
    ans=phi(n,a)+(b+a-2)*(b-a+1)//2
    for i in range(a,b):
        y=n//ps[i]
        ans-=pi(y)
        if i<c:
            for j in range(i,pi(isqrt(y))):
                ans-=pi(y//ps[j])-j
    return ans

if '--arithmetic-only' not in sys.argv:
    total=pi(e[-1])
    for j,(t,U,R) in enumerate(zip(e,upper,right)):
        assert U>=pi(t) and pi(R)>=min(U,total)
        if t<=bmax:assert U==pi(t)
    print('knots, ranks at global endpoint and at bmax:',len(e),total,pi(bmax),flush=True)
for lo,hi,na,pilo in cfg['g']:
    assert hi<=bmax and na==pi(hi)-pi(lo) and pilo==pi(lo)

def exp_trunc(x):
    s=w=Q(1)
    for j in range(1,141):w*=x/j;s+=w
    return s
K=Q(4284,100)
assert exp_trunc(K)>B
levels=cfg['layers']
for (u,h,lower_x) in levels:assert int(lower_x)<=exp_trunc(K*u/10**6)
assert levels[0][0]==0 and levels[-1][0]+levels[-1][1]==10**6
assert all(u+h==v for (u,h,_),(v,_,_) in zip(levels,levels[1:]))
print('exact rational height floor checks:',len(levels),flush=True)

# Four unordered prime factors with repetitions allowed. Round logarithmic tags
# down, then use the S_4 cycle index for the multiset generating polynomial.
d=1024
idx=[]; num=den=1; last=pi(z)
while z**4*num<B*den:
    num*=d+1;den*=d
    end=min((z*num-1)//den,(B-1)//z**3)
    r=pi(end);idx.append(r-last);last=r
J=len(idx)-1
def perm_count(cycles):
    f=[1]+[0]*J
    for c in cycles:
        g=[0]*(J+1)
        for j,v in enumerate(idx[:J//c+1]):
            if v:
                for l in range(J-c*j+1):
                    g[l+c*j]+=f[l]*v
        f=g
    return sum(f)
four=sum(m*perm_count(c) for m,c in [(1,(1,1,1,1)),(6,(1,1,2)),(3,(2,2)),(8,(1,3)),(6,(4,))])//24
print('four-factor independent 1024-bin cap:',four,flush=True)
assert four<=21416854202
