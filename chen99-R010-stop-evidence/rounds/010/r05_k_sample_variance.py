"""Exact hit counts on one true original cell via bit-sliced arithmetic.
The full 663-auxiliary K sample is computed without enumerating a*b*c triples.
Also solve the finite moment relaxation with exact known prefix and product-cap constraints.
"""
from fractions import Fraction as F
from math import isqrt,prod
from collections import Counter,defaultdict
from r05_dyadic import log,ceil
N=4*10**18+12;Bwin=401*10**16;W=(3,5,7,11,13)
al,ah,bl,bh,cl,ch=5000,47138,47138,48611,49857,50246
assert al<ah<=bl<bh<=cl<ch and ah*bh*ch<=4*10**18-5001
# This is the exact original cell already established in r05_low_moment_actual.py.
flags=bytearray(b'\1')*(ch+1);flags[:2]=b'\0\0'
for p in range(2,isqrt(ch)+1):
    if flags[p]:flags[p*p::p]=b'\0'*((ch-p*p)//p+1)
A=[p for p in range(al+1,ah+1) if flags[p]];B=[p for p in range(bl+1,bh+1) if flags[p]];C=[p for p in range(cl+1,ch+1) if flags[p]]
aux=[p for p in range(17,5001) if flags[p]]
assert (len(A),len(B),len(C),len(aux))==(4194,137,37,663)
assert all(N%p for p in W+tuple(aux))
assert prod(aux[:12])<=Bwin<prod(aux[:13])
KCAP=12;sz=len(B)*len(C);abits=(1<<len(A))-1
eligible=[abits]*sz

def hit_mask(p):
    mask={}
    for j,a in enumerate(A):
        r=a%p;mask[r]=mask.get(r,0)|(1<<j)
    bs=[N*pow(b,-1,p)%p for b in B];cs=[pow(c,-1,p) for c in C]
    return [mask.get(b*c%p,0) for b in bs for c in cs]

for p in W:
    for i,v in enumerate(hit_mask(p)):eligible[i]&=~v
m=sum(x.bit_count() for x in eligible);assert m==5481077
print('target',N,'whole true sample m',m,'B,C pair slots',sz,'K product cap',KCAP,flush=True)

# Store four binary digit bitmaps of the count K for every b,c pair.
# Each individual bit position corresponds to one possible a and is a separate
# binary counter; arbitrary-precision bitwise ops update all positions together.
K=[[0]*4 for _ in range(sz)]
scale=1000;U=ceil(scale*log(Bwin)[1]);P149=[p for p in aux if p<=149]
Wgt={p:int(scale*log(p)[0]) for p in aux}
assert min(Wgt.values())>0
# All actual hits' log product <= log Bwin, so no eligible count can overflow.
LOG=[[0]*(U.bit_length()+1) for _ in range(sz)]

def add(bits,mask,start=0):
    j=start;carry=mask
    while carry:
        assert j<len(bits)
        old=bits[j];bits[j]=old^carry;carry=old&carry;j+=1

def equal(bits,k,domain):
    v=domain
    for j,b in enumerate(bits):v &= b if k>>j&1 else ~b
    return v

def leq(bits,t,domain):
    if t<0:return 0
    if t>=1<<len(bits):return domain
    equal_sofar=domain;less=0
    for j in range(len(bits)-1,-1,-1):
        if t>>j&1:
            less|=equal_sofar&~bits[j];equal_sofar&=bits[j]
        else:equal_sofar&=~bits[j]
    return less|equal_sofar

prefix_limits=(29,47,149,499,5000);lasts={max(p for p in aux if p<=u):u for u in prefix_limits}
histories={};jointcap=None;prefplanes=None
outside=[p for p in aux if p>149]
mincost=[0]
for p in outside[:KCAP]:mincost.append(mincost[-1]+Wgt[p])

for p in aux:
    masks=hit_mask(p)
    # All three factors units modulo p, so this exact mask is the true event
    # p | N-abc. It is intersected with the same eligible sample on every step.
    for i,mask in enumerate(masks):
        mask&=eligible[i]
        if not mask:continue
        add(K[i],mask)
        if p<=149:
            amt=Wgt[p]
            for j in range(amt.bit_length()):
                if amt>>j&1:add(LOG[i],mask,j)
    if p not in lasts:continue
    u=lasts[p];hh=[0]*(KCAP+1)
    for i,dom in enumerate(eligible):
        for k in range(KCAP+1):hh[k]+=equal(K[i],k,dom).bit_count()
    assert sum(hh)==m;histories[u]=hh
    print('prefix',u,'prime count',sum(q<=u for q in aux),'K histogram',hh,flush=True)
    if u==149:
        # Prefix product cap using actual bit-sliced sum of directed log weights,
        # not merely the number of known hits. If r outside primes hit, their
        # distinct product is at least the product of the r smallest outside primes.
        jointcap=defaultdict(int);prefplanes=[row[:] for row in K]
        for i,dom in enumerate(eligible):
            prev=dom
            # Descending possible r builds mutually exclusive exact capacity classes.
            caps=[leq(LOG[i],U-t,dom) for t in mincost]
            assert caps[0]==dom and all(caps[j]&~caps[j-1]==0 for j in range(1,len(caps)))
            for r,x in enumerate(caps):
                x &= ~caps[r+1] if r+1<len(caps) else dom
                if not x:continue
                for k in range(KCAP+1):
                    y=(x & equal(K[i],k,dom)).bit_count()
                    if y:jointcap[k,min(KCAP,k+r)]+=y
        assert sum(jointcap.values())==m
        del LOG

# Directed exact arithmetic for moments and the ideal benchmarks.
fullH=sum(F(1,p-1) for p in aux);fullQ=sum(F(1,(p-1)**2) for p in aux)
H149=sum(F(1,p-1) for p in P149)
E2full=(fullH**2-fullQ)/2
for u,hh in histories.items():
    xs=[F(1,p-1) for p in aux if p<=u];H=sum(xs);Q=sum(x*x for x in xs);E2=(H*H-Q)/2
    a1=sum(k*n for k,n in enumerate(hh));a2=sum(k*(k-1)//2*n for k,n in enumerate(hh))
    vv=sum(n*(k-H)**2 for k,n in enumerate(hh));e1=m*H-a1;e2=a2-m*E2
    assert 2*e1+e2==(F(5,2)-H)*e1+(vv-m*(H-Q))/2
    if u==29:assert (a1,a2)==(1091778,80188) # cross-check exact separate CRT method
    print('moments',u,'A1,A2',a1,a2,'actual mean',float(F(a1,m)),'ideal mean',float(H),
          'center variance per atom',float(vv/m),'ideal variance',float(H-Q),
          'mean deficiency',float(e1),'two-hit excess',float(e2),'P2 adverse cost',float(2*e1+e2),flush=True)
final=histories[5000];A1=sum(k*n for k,n in enumerate(final));A2=sum(k*(k-1)//2*n for k,n in enumerate(final))
V=sum(n*(k-fullH)**2 for k,n in enumerate(final));e1=m*fullH-A1;cost=2*e1+(A2-m*E2full)
# Exact prefix-tail covariance/cross two-hit sum measured on the same sample.
cross=0;joint_actual=defaultdict(int)
for i,dom in enumerate(eligible):
    prior=[equal(prefplanes[i],k,dom) for k in range(KCAP+1)]
    after=[equal(K[i],k,dom) for k in range(KCAP+1)]
    for k,x in enumerate(prior):
        if not x:continue
        for t in range(k,KCAP+1):
            n=(x&after[t]).bit_count()
            if n:joint_actual[k,t-k]+=n;cross+=k*(t-k)*n
assert sum(joint_actual.values())==m
print('prefix 149 with tail joint K histogram',sorted(joint_actual.items()),flush=True)
print('actual cross A2',cross,'ideal',float(m*H149*(fullH-H149)),'error',float(cross-m*H149*(fullH-H149)),flush=True)

# Solve exactly the continuous relaxation of worst variance given the measured
# prefix K distribution, its per-sample product/total K upper cap, and the
# *exact same full A1* (this is a much stronger premise than just ideal mean).
# Convexity puts all mass at k or cap. Each unit of added mean pays slope
# k+cap-2H. Greedy descending slopes is the exact fractional knapsack optimum.
base=sum(k*n for (k,cap),n in jointcap.items());vbase=sum(n*(k-fullH)**2 for (k,cap),n in jointcap.items())
assert base==sum(k*n for k,n in enumerate(histories[149]))<=A1
need=A1-base;lp=vbase;feasible=vbase
for (k,cap),n in sorted(jointcap.items(),key=lambda item:sum(item[0]),reverse=True):
    r=cap-k
    if not r:continue
    take=min(need,n*r);need-=take
    lp+=take*(k+cap-2*fullH)
    t,rem=divmod(take,r)
    feasible+=t*((cap-fullH)**2-(k-fullH)**2)
    if rem:feasible+=(k+rem-fullH)**2-(k-fullH)**2
assert need==0 and lp>=feasible and lp-feasible<=KCAP*KCAP/4 and lp>=V
ideal_var=fullH-fullQ
worst=(F(5,2)-fullH)*e1+(lp-m*ideal_var)/2
# Latest stated L/M common uniform tolerance; only an *illustrative* local quota.
quota=F('0.0106980844')*m*(2*fullH+E2full)
print('prefix-product capacity histogram',sorted(jointcap.items()),flush=True)
print('same exact A1 constrained LP optimum variance',float(lp/m),'near-integral feasible variance',float(feasible/m),'true',float(V/m),'gap from optimum',float(lp-feasible),flush=True)
print('same exact A1 relaxed worst P2 error',float(worst),'actual',float(cost),'illustrative local quota',float(quota),'worst/quota',float(worst/quota),flush=True)
print('bitset operations count per p, actual pair slots',sz,'all auxiliaries',len(aux),'no triple enumeration',flush=True)
