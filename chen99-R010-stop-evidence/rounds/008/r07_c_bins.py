"""Independently generate the coarse window table used by r07_pair_residues.js."""
from bisect import bisect_right
from fractions import Fraction
from math import isqrt
import json

B=4_010_000_000_000_000_000
Z=40_000


def generate():
    max_b=isqrt((B-1)//(Z+1))
    exact=max_b+max_b//64+16
    composite=bytearray(exact+1)
    for p in range(2,isqrt(exact)+1):
        if not composite[p]:
            composite[p*p::p]=bytes([1])*((exact-p*p)//p+1)
    primes=[p for p in range(2,exact+1) if not composite[p]]

    def cap(x):
        if x<=exact:
            return bisect_right(primes,x)
        k=x.bit_length()-1
        r=Fraction(x-(1<<k),x+(1<<k))
        f=r*r
        # Lower sum in the positive atanh expansion for log(x/2**k).
        poly=sum(f**j/(2*j+1) for j in range(5))
        lower=k*Fraction(693147,10**6)+2*r*poly
        return int(x/(lower-Fraction(11,10)))

    hi=(B-1)//((Z+1)**2)
    edges=[Z]
    while edges[-1]<hi:
        edges.append(min(hi,edges[-1]*65//64))
    caps=[]
    for t in edges:
        caps.append(max(caps[-1] if caps else 0,cap(t)))
    groups=[]
    a=Z
    while (a+1)**3<B:
        nxt=a*17//16
        low=bisect_right(primes,a)
        groups.append([a,nxt,bisect_right(primes,nxt)-low,low])
        a=nxt
    return [max_b,edges,caps,groups]


if __name__=='__main__':
    print(json.dumps(generate(),separators=(',',':')))
