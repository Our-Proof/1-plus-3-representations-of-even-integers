"""Certified CRT populations for a prime-gap window with prescribed unit phases."""
from math import gcd,prod
from lead_gap_210_classes import omega

A=142*10**18
H=4*10**18

def phase_count(base, primes, offsets, unit):
    """Count residues N=base*t modulo base*prod(primes) covering every offset."""
    if any(base%p==0 for p in primes):
        raise ValueError('auxiliary primes must be coprime to base')
    sizes=[p-(p in unit) for p in primes]
    # A unit condition removes the zero phase for this prime.
    rows=[[1<<(d%p) if d%p or p not in unit else 0 for p in primes] for d in offsets]
    def fold(j,used):
        if j==len(rows):
            return prod(n-mask.bit_count() for mask,n in zip(used,sizes))
        return fold(j+1,used)-fold(j+1,[mask|v for mask,v in zip(used,rows[j])])
    return fold(0,[0]*len(primes))

def period_bound(base,primes,s,low,high,nonzero):
    bad=[d for d in range(s,s+1854,2) if gcd(d,base)==1 and omega(d)>2]
    ways=phase_count(base,primes,bad,nonzero)
    period=base*prod(primes)
    ncycles=(high//base-low//base)//prod(primes)
    return bad,ways,period,ncycles,ncycles*ways

if __name__=='__main__':
    primes=(7,11,13,17,19,23,29,31,37,41,43,47)
    for base,aux,nonzero in ((330,tuple(p for p in primes if 330%p),{7}),
                             (30,primes,set(primes))):
        print(base,period_bound(base,aux,3,10**20,A,nonzero),flush=True)
