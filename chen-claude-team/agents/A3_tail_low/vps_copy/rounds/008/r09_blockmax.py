"""Check all left endpoint exceptions and named maximal gaps for the PGS work blocks."""
from math import isqrt
from r09_pgs_edges import certify,composite

UNIT=10**15
# PGS Reservations, tab 1e16-1e19, rows 214,229,255.
BLOCKS=((4000,4100,1306,4044506208038374597),
        (5500,5600,1330,5521255742870476867),
        (8100,8200,1308,8120555548330394801))

def small_prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def main():
    primes=[p for p in range(3,2001,2) if small_prime(p)]
    for i,j,g,p in BLOCKS:
        lo,hi=i*UNIT,j*UNIT
        assert lo<=p<p+g<hi
        certify(p)
        certify(p+g)
        assert all(composite(t) for t in range(p+1,p+g))
        edges=[]
        for n in range((-(-lo//210))*210,lo+1331,210):
            for q in primes:
                r=n-q
                if pow(2,r-1,r)!=1:
                    continue
                certify(r)
                edges.append((n,q))
                break
            else:
                raise AssertionError(n)
        print(i,j,'max',g,'max start residue',p%210,'left witnesses',edges,
              'total 210-multiples', (hi+1330)//210-(lo-1)//210)
    print('Lucas nodes',certify.cache_info().currsize)

if __name__=='__main__':
    main()
