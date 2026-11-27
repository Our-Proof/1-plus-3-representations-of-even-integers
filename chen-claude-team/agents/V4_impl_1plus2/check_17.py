import math, random, itertools
from fractions import Fraction as Q
h=1/16
def isp(n): return n>1 and all(n%d for d in range(2,int(n**.5)+1))
primes=[p for p in range(3,48) if isp(p)]   # 14 primes
cost=[math.ceil(math.log(p)/h-1e-12) for p in primes]
n=len(primes)
def accepted(K,side):
    out=[]
    def rec(lim,c,r,mask):
        out.append((mask,1 if r%2==0 else -1))
        for i in range(lim-1,-1,-1):
            j=cost[i]; step=r+1
            tested=(step%2==1) if side==0 else (step%2==0)
            if c<j or (tested and not c>3*j): continue
            rec(i,c-j,r+1,mask|1<<i)
    rec(n,K,0,0); return out
def ph(m):
    r=1
    for i in range(n):
        if m>>i&1: r*=primes[i]-1
    return r
def phs(m):
    r=1
    for i in range(n):
        if m>>i&1: r*=primes[i]-2
    return r
def prod_(m):
    r=1
    for i in range(n):
        if m>>i&1: r*=primes[i]
    return r
def deg(m): return sum(cost[i] for i in range(n) if m>>i&1)
def Fsigma(sig):
    def F(m):
        d=prod_(m); D=Q(phs(m),ph(m)); 
        C=Q(1,ph(m)); 
        for i in range(n):
            if m>>i&1: C*=Q(2*primes[i]-3,primes[i])
        return (float(D)**(1-sig))*(float(C)**sig)
    return F
tests={'phi,F=D^(1-s)C^s s=0':('phi',Fsigma(0)),'phi,s=1/2':('phi',Fsigma(.5)),'phi,s=1':('phi',Fsigma(1)),'phi,s=1/4':('phi',Fsigma(.25)),
       'phis,F=1':('phis',lambda m:1.0),'phis,F=deg':('phis',lambda m:float(deg(m))),'phis,F=1/f (sigma=1!)':('phis',lambda m:1.0/prod_(m)),
       'phi,F=1/f':('phi',lambda m:1.0/prod_(m))}
random.seed(5)
worst={k:0.0 for k in tests}
for K,side in ((200,0),(260,0),(230,1)):
    acc=accepted(K,side)
    for trial in range(40):
        E=[i for i in range(n) if random.random()<0.6]
        Em=sum(1<<i for i in E)
        if not E: continue
        def A(Emask):
            d={}
            for m,s in acc:
                if m&~Emask: continue
                sub=m
                while True:
                    d[sub]=d.get(sub,0)+Q(s,ph(m)); 
                    if sub==0:break
                    sub=(sub-1)&m
            return d
        AE=A(Em)
        for pi_ in E:
            Ep=Em&~(1<<pi_)
            AEp=A(Ep)
            g=Q(1,primes[pi_]-1)
            for name,(kind,F) in tests.items():
                w=ph if kind=='phi' else phs
                lhs=(1-g)*sum(w(f)*abs(x)*F(f) for f,x in AEp.items())
                rhs=sum(w(f)*abs(x)*F(f) for f,x in AE.items())
                if rhs>0: worst[name]=max(worst[name],float(lhs)/float(rhs))
for k,v in worst.items(): print(f'{k:28s} max LHS/RHS = {v:.6f}  {"OK" if v<=1+1e-12 else "VIOLATED"}')
