"""Count certified 210-multiples in the extended finite prime-gap interval."""
from math import gcd, isqrt

SMALL=(11,13,17,19,23,29,31,37,41,43,47)
BAD=(1331,1573)

def omega(n):
    k=0
    for p in range(2,isqrt(n)+1):
        while n%p==0:
            n//=p
            k+=1
    return k+(n>1)

def accepted(low,high):
    # We count low < 210t <= high by complementing two nondivisibility events.
    low,high=low//210,high//210
    def avoids(offsets):
        def visit(j,a,m,sign):
            if j==len(SMALL):
                return sign*((high-a)//m-(low-a)//m)
            l=SMALL[j]
            total=visit(j+1,a,m,sign)
            for b in {d*pow(210,-1,l)%l for d in offsets}:
                t=(b-a)*pow(m,-1,l)%l
                total+=visit(j+1,a+m*t,m*l,-sign)
            return total
        return visit(0,0,1,1)
    return high-low-avoids(BAD[:1])-avoids(BAD[1:])+avoids(BAD)

if __name__=='__main__':
    assert [d for d in range(3,1856,2) if gcd(d,210)==1 and omega(d)>2]==list(BAD)
    def direct(n):
        return n%210==0 and all(any((n-d)%p==0 for p in SMALL) for d in BAD)
    lo,hi=10**20,142*10**18
    tail=lo+10**5
    assert accepted(lo,tail)==sum(direct(n) for n in range(lo+1,tail+1))
    total=accepted(lo,hi)
    already=hi//2310-lo//2310
    print('certified',total,'including 2310 multiples',already,'other 210 multiples',total-already)
