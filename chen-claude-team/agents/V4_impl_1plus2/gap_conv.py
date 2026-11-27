import sys, math
sys.dont_write_bytecode=True
h=1/16
def isp(n): return n>1 and all(n%d for d in range(2,int(n**.5)+1))
def gapK(cutoff,K,side=0):
    primes=[p for p in range(3,int(math.exp(cutoff*h))+1) if isp(p)]
    cost=[math.ceil(math.log(p)/h-1e-12) for p in primes]
    n=len(primes); terms=[]
    sys.setrecursionlimit(10000)
    def rec(lim,c,r,gd):
        terms.append((1 if r%2==0 else -1)*gd)
        for i in range(lim-1,-1,-1):
            j=cost[i]; step=r+1
            tested=(step%2==1) if side==0 else (step%2==0)
            if c<j or (tested and not c>3*j): continue
            rec(i,c-j,r+1,gd/(primes[i]-1))
    rec(n,K,0,1.0)
    V=1.0
    for p in primes: V*=1-1/(p-1)
    return len(primes),len(terms),math.fsum(terms)/V-1
for cutoff,K in ((68,205),(68,int(.3*42.83*16)),(72,int(.315*42.83*16)),(76,int(.3375*42.83*16)),(80,int(.3525*42.83*16))):
    print(cutoff,K,gapK(cutoff,K))
