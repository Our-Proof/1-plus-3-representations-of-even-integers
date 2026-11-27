import sys, math
sys.dont_write_bytecode=True
sys.path.insert(0, r'e:\code\chen\chen-claude-team\review_1plus2\snapshot')
from fractions import Fraction as Q
from finite import odd_primes, floor_exp
from ordinary import PrimeGrid, Sieve
# independent cost: j = ceil(log p / h), h=1/16, with exact comparison via bins e^{(j-1)h} < p <= e^{jh}
h=1/16
primes=[p for p in odd_primes(60)]
primes=[p for p in primes if p<=58]
cost=[ math.ceil(math.log(p)/h - 1e-12) for p in primes]
# sanity against boundaries
for p,c in zip(primes,cost):
    assert math.exp((c-1)*h)<p<=math.exp(c*h)+1e-12, (p,c)
print('primes',primes); print('costs',cost)
n=len(primes)
g=[Q(1,p-1) for p in primes]
V=Q(1)
for x in g: V*=1-x
print('Vlo exact (all odd primes<=58)=',float(V))
def brute(K,side):
    cnt=0; tot=Q(0)
    stack=[(n,K,0,Q(1))]  # next index limit (exclusive), remaining, depth, g(d)
    maxf=0
    # recursion
    def rec(lim,c,r,gd):
        nonlocal cnt,tot
        cnt+=1
        tot+= (1 if r%2==0 else -1)*gd
        for i in range(lim-1,-1,-1):
            j=cost[i]
            step=r+1
            tested=(step%2==1) if side==0 else (step%2==0)
            if c<j: 
                continue    # cannot afford (should not happen at untested steps)
            if tested and not (c>3*j): continue
            rec(i,c-j,r+1,gd*g[i])
    rec(n,K,0,Q(1))
    return cnt,tot/V
sv=Sieve(odd_primes(floor_exp(Q(19))),Q(1,16),397,243)
sv.advance(65)
import time
t=time.time()
bad=0
for K in list(range(65,398,7))+[336,397]:
    for side in (0,1):
        if side==1 and K<65: continue
        cnt,ratio=brute(K,side)
        gap=(ratio-1) if side==0 else (1-ratio)
        cg=sv.gaps[side][K]/1e28; cc=sv.counts[side][K]
        ok=(cnt<=cc) and (gap<=cg*(1+1e-12)+1e-15) and gap>=-1e-12
        if not ok or K in (336,397,65) : print(K,side,'brute count',cnt,'code',cc,'gap',float(gap),'code',cg,'OK' if ok else 'BAD')
        bad+= (not ok)
print('bad',bad,'time',time.time()-t)
