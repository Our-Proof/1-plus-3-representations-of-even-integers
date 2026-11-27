"""Integer verification of the four-factor cap, prefix charges and class sizes."""
from fractions import Fraction as F
from functools import cache
from math import isqrt
A, B, Z = 4*10**18, 401*10**16, 40_000
top = (B-1)//Z**3
sieve = bytearray(top+1)
for p in range(2, isqrt(top)+1):
    if not sieve[p]:
        sieve[p*p::p] = b'\x01' * ((top-p*p)//p+1)
primes = [p for p in range(2, top+1) if not sieve[p]]
aux = [p for p in primes if 7 < p <= 89]
def count(d, i):
    if d>B:
        return 0
    if i == len(aux):
        return B//d-(A-1)//d
    return count(d, i+1)-count(d*aux[i], i+1)
empty, total = count(210,0), B//210-(A-1)//210
print("empty, nonempty, total",empty,total-empty,total)

edges = []
u, v = 1, 1
while Z**4*u < B*v:
    u *= 257
    v *= 256
    edges.append((Z*u-1)//v)
n = len(edges)
dp = [[0]*n for _ in range(5)]
dp[0][0] = 1
j=0
for p in primes:
    if p<=Z: continue
    while p>edges[j]: j+=1
    for k in range(1,5):
        for s in range(j,n):
            dp[k][s]+=dp[k-1][s-j]
u4=sum(dp[4])
print("four-factor upper",u4)

@cache
def log_ratio(r):
    t=(r-1)/(r+1)
    low=2*sum(t**j/j for j in range(1,60,2))
    return low,low+2*t**61/(61*(1-t*t))
def weight(x):
    e=x.bit_length()-1
    lo,hi=log_ratio(F(x,2**e))
    ll,hh=log_ratio(F(2))
    def ceil(v): return -((-v.numerator)//v.denominator)
    wlo=ceil((ll*e+lo)*F(25*10**6,1071))
    whi=ceil((hh*e+hi)*F(25*10**6,1071))
    assert wlo==whi
    return whi
prefix=[789690860987551,1765317398189595,2811353603656985,
        3903027638932943,5028214630732028,6180466521520583,7354767842525014]
full=7710620915914184+u4
pop=[x+(u4 if j*B//8>=Z**4 else 0) for j,x in enumerate(prefix,1)]
weights=[weight((32*(B-2)+33)//34)]
for j in range(1,8): weights.append(min(weights[-1],weight(B-j*B//8)))
major=(weights[-1]*full+sum((a-b)*min(u,full) for a,b,u in zip(weights,weights[1:],pop))+999999)//10**6
bad=major-350299275935522
print("weights, prefix, bad, net",weights,major,bad,7269605800772736-bad)
