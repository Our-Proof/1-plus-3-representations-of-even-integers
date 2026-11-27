import sys, math
sys.dont_write_bytecode=True
from fractions import Fraction as Q
# independent implementation, own prime list/costs (no author imports except none)
h=1/16
def isp(n): return n>1 and all(n%d for d in range(2,int(n**.5)+1))
primes=[p for p in range(3,59) if isp(p)]
cost=[math.ceil(math.log(p)/h-1e-12) for p in primes]
n=len(primes)
block=[i for i,p in enumerate(primes) if p<=47]
nonblock=[i for i in range(n) if i not in block]
a=42.83; b=43.0
V=1.0
for p in primes: V*=1-1/(p-1)
Vlo=V
def accepted(K,side):
    out=[]  # (mask, sign)
    def rec(lim,c,r,mask):
        out.append((mask,1 if r%2==0 else -1))
        for i in range(lim-1,-1,-1):
            j=cost[i]; step=r+1
            tested=(step%2==1) if side==0 else (step%2==0)
            if c<j or (tested and not c>3*j): continue
            rec(i,c-j,r+1,mask|1<<i)
    rec(n,K,0,0)
    return out
def phi_of(mask,idx):
    r=1
    for i in idx:
        if mask>>i&1: r*=primes[i]-1
    return r
def folded_mass(K,side):
    acc=accepted(K,side)
    bm=sum(1<<i for i in block)
    A={}   # (vmask,u-submask-of-block)->Fraction
    for m,s in acc:
        v=m&~bm; c=m&bm
        ph=phi_of(c,block)
        sub=c
        while True:
            A[(v,sub)]=A.get((v,sub),0)+Q(s,ph)
            if sub==0:break
            sub=(sub-1)&c
    M=Q(0);Mom=Q(0)
    for (v,u),val in A.items():
        pu=phi_of(u,block)
        deg=sum(cost[i] for i in range(n) if (v|u)>>i&1)
        M+=pu*abs(val); Mom+=pu*abs(val)*deg
    return len(acc),float(M),float(Mom)
def coef(kh):  # beta_zero_bound
    return max(0.6, 50/193*kh-115/386+0.6*math.exp(-kh/2))
unit=6/Vlo*math.exp(-a/2)
def gap_lower(K):
    tot=0.0
    acc=accepted(K,1)
    s=sum(sg*math.prod(1/(primes[i]-1) for i in range(n) if m>>i&1) for m,sg in acc)
    return 1-s/Vlo
best=None
for K in range(65,398,1):
    cnt,M,Mom=folded_mass(K,1) if K in (336,) else (None,None,None)
    if K==336:
        gl=gap_lower(K)
        c1=unit*coef(K*h)*len(accepted(K,1))
        c2=unit*min(coef(K*h)*M, 0.6*M+50/193*h*Mom)
        print('K',K,'count',cnt,'foldedM',M,'Mom',Mom,'gap',gl,'charge plain',c1,'folded',c2)
        print('lower (indep)=',1-gl-min(c1,c2))
