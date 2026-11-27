"""Directed bounds for the shared 18-shift decoder with 13 or 14 target rows."""
from r05_dyadic import F, Xmin, eps, eta, ceil, decimals, log
from r05_dyadic_split import primes

def bounds(top, low, cap, misses, last=113):
    def up(value):
        return F(ceil((top+log(value)[1])*10**8),10**8)
    osc=F(2,1+F(2,Xmin))
    scaled=F(osc,101)/up(F(2,101))
    source=osc*F(276,101)*(F(1,8)-eps-4*eta/low**3)*sum(1/up(F(8+j,808)) for j in range(1,9))
    hundred=osc*2*((1-eps)/100-F(3,840*(low+4)))/up(2)
    total=source+hundred
    missing=0
    for i,q in enumerate(primes[1:],1):
        if q>last:break
        mass=F(18,q-1)
        charge=F(min(18,q-19),840)
        for r in primes[:i]:
            count=18-18//r
            mass-=F(count,(q-1)*(r-1))
            charge+=F(count,840 if r*q<=10000 else 160)
        good=(1-eps)*mass-3*eta/low**3-F(3,low)*charge
        if good>0:
            total+=scaled*cap*good
            missing+=scaled*(F(1,5760)+F(3,160*low))*misses
    return total-missing
if __name__=='__main__':
    for c,miss in ((13,0),(14,0),(14,50),(14,100)):
        v=min(bounds(65,37,c,miss),bounds(67,60,c,miss))
        print('cap, missing rows of one copy, lower:',c,miss,decimals(v))
    assert min(bounds(65,37,13,0),bounds(67,60,13,0))>F(11,100)
