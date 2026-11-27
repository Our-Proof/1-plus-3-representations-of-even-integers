"""Independent arithmetic of the prefix masses and the exceptional-set first moment."""
from bisect import bisect_right
from fractions import Fraction
from itertools import product
from json import loads
from math import ceil, gcd, prod
from pathlib import Path
import sys
p=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(p/'004'),str(p/'003')]
from r08_p2_fine import dusart_upper, prime_list, SIEVE_LIMIT
from r08_grid import power_sum_prefixes

A=4*10**18;B=401*10**16;z=3000
Q=(3,5,7,11,13);W=prod(Q)


def count_degree(k,ps):
    R=Fraction(65,64)
    price=Fraction(z**k)
    upper_edge=Fraction(z)
    previous=bisect_right(ps,z)
    bins=[]
    while price<B:
        price*=R;upper_edge*=R
        maximum=min((upper_edge.numerator-1)//upper_edge.denominator,(B-1)//z**(k-1))
        value=max(previous,dusart_upper(maximum,ps))
        bins.append(value-previous);previous=value
    return power_sum_prefixes(bins,k)[k][-1]


def row(D,L,tail):
    # Directly count cyclic classes p in (Z/W)^* and N in Z/(2W), independently of Mobius.
    allowed=[s for s in range(W) if gcd(s,W)==1 and gcd(s+1,W)==D]
    Nclasses=[s for s in range(0,2*W,2) if gcd(s,W)==D]
    C=sum((B-s)//(2*W)-(A-s)//(2*W) for s in Nclasses)
    forced=D if D%3==0 else 3*D
    E=0
    for d in range(forced,W+1,forced):
        if W%d==0:
            E+=7_100_000_000+580_000_000*(d-1).bit_length()
    ratio=Fraction(len(allowed),5760)
    per=ceil((B-A)*ratio*Fraction(25,1071))+E
    return C,max(0,C-tail*per//L),ratio

if __name__=='__main__':
    primes=prime_list(SIEVE_LIMIT)
    counts=[count_degree(k,primes) for k in (3,4,5)]
    total=sum(counts)
    lower={int(k):int(v) for k,v in loads((Path(__file__).with_name('r05_lower_masks.json')).read_text()).items()}
    rows=[row(D,L,total) for D,L in lower.items()]
    assert sum(C for C,count,rho in rows)==(B-A)//2
    assert sum(rho for C,count,rho in rows)==1
    print('degrees, population, minimum successful N',counts,total,sum(count for C,count,rho in rows))
    h=10**12
    per=ceil(Fraction(h*25,2142))+8260000000
    loss=sum(total*per//lower[D] for D in (1,3))
    print('subwindow lower from two classes',h//2-loss)
