from math import log,pi
al=1.93; s=2.43
def isp(n):
    return n>1 and all(n%d for d in range(2,int(n**.5)+1))
P=[p for p in range(2,129) if isp(p)]
ps=sum(log(p)/(p**s-1) for p in P)
tail=128**(1-s)/(1-128**(-s))*(log(128)/(s-1)+1/(s-1)**2)
big=sum(log(p)/(p**s-1) for p in range(2,2000000) if True) if False else None
x=(s+1)/2
arch=log(x)-1/(2*x)
tot=(-log(pi)/2+arch/2+ps+tail)/al
print(ps,tail,arch,tot,-1/16)
