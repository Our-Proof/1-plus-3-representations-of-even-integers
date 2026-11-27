"""Count residue classes giving a Chen witness by the published 1854 gap bound."""
from collections import Counter, defaultdict
from math import gcd, isqrt, prod

H=4*10**18
U=142*10**18
SMALL=(7,11,13,17,19,23,29,31,37,41,43,47,53)
GAP=1854


def omega(n):
    count=0
    for p in range(3,isqrt(n)+1,2):
        while n%p==0:
            n//=p
            count+=1
    return count+(n>1)


def blockers(modulus, residue, start=3):
    return [d for d in range(start,start+GAP,2)
            if gcd(residue-d,modulus)==1 and omega(d)>2]


def classes(base, ds, primes, allowed):
    """State = offsets for which no divisor of N-d has yet been found."""
    states={(1<<len(ds))-1:1}
    mod=base
    for q in primes:
        residues=allowed.get(q,range(q))
        hits=Counter(sum(1<<j for j,d in enumerate(ds) if d%q==r) for r in residues)
        after=defaultdict(int)
        for key,n in states.items():
            for hit,m in hits.items():
                after[key & ~hit]+=n*m
        states=after
        mod*=q
        covered=states.get(0,0)
        print(q,mod,covered, (U-H)//mod*covered,'states',len(states),flush=True)
    return mod,states.get(0,0)


if __name__=='__main__':
    ds=blockers(30,0)
    print('30 | N, 7 does not divide N: offsets',ds,flush=True)
    classes(30,ds,SMALL,{7:range(1,7)})
