"""Independent arithmetic and small-wheel checks for lead_fixed_cubic/lead_fixed_wheel."""
from math import gcd,prod,isqrt
from functools import lru_cache
from itertools import combinations
from lead_fixed_wheel import wheel_extrema,lower_counts
A=4*10**18;CAP=3_000_000**3

def own(n):
    a=2;b=3
    while a*a*a<=n:a*=2
    while (b-1)**3<=n:b*=3
    return a,b
start=[A,(3**13-1)**3,2**63]
assert start==sorted(start) and start[-1]<CAP<2**66 and CAP<(3**14-1)**3
vals=[]
for n in start:
    a,b=own(n);vals.append((n,a,b,(n-5)//(a*b)))
assert min(v[-1] for v in vals)==404017
print('exact parameter changes',vals)
# Enumerate pairs of actual forbidden classes, not translated first-to-zero difference.
lo=[35]*36;hi=[0]*36
for a,b in combinations(range(5),2):
    for c,d in combinations(range(7),2):
        x=[int(k%5 not in (a,b) and k%7 not in (c,d)) for k in range(35)]*2
        for st in range(35):
            n=0
            for j in range(36):
                lo[j]=min(lo[j],n);hi[j]=max(hi[j],n)
                if j<35:n+=x[st+j]
assert (lo,hi)==wheel_extrema(35)
assert lo[-1]==hi[-1]==15
print('wheel35 exact all unordered residue pair configurations',len(list(combinations(range(5),2)))*len(list(combinations(range(7),2))))
# On a finite toy wheel with {5,7,11}, for each translated difference d and every start,
# directly check a sample of lengths against the lead recurrence. The base exact extremes
# and all allowed occurrence-length pairs have already been independently enumerated.
from random import Random
rng=Random(2011)
for n in range(0,78):
    p=11;actual=[]
    for a,b in combinations(range(p),2):
        actual.append(sum((n//p+int(x<n%p)) for x in (a,b)))
    k,r=divmod(n,p)
    expect={(2-i)*k+i*(k+1) for i in range(max(0,2-(p-r)),min(2,r)+1)}
    assert set(actual)==expect
for _ in range(200):
    n=rng.randrange(1,1500);start0=rng.randrange(385);bans={p:rng.sample(range(p),2) for p in (5,7,11)}
    actual=sum(all(x%p not in bs for p,bs in bans.items()) for x in range(start0,start0+n))
    rows=lower_counts(n,11);_,l,h=rows[-1];assert l<=actual<=h
print('all 78 residue-occurrence-length configurations and 200 toy shifted intervals pass')
