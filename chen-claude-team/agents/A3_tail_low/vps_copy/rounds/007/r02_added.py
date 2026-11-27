"""Upper bound the number of true wheel survivors lost by each additional prime."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1] / '005'))
from r02_conditioned import factor_pairs, prime_list, SIEVE_LIMIT
from bisect import bisect_right

H=401*10**16
z=30000
X=3_906_931_112_337_801_543
W=15015
limit=2000


def one(q,table,ps):
    counts=[0]*q
    pos=bisect_right(ps,z)
    largest=0
    total=0
    for x,pairs in table:
        while pos<len(ps) and ps[pos]<=x:
            r=ps[pos]%q
            counts[r]+=1
            largest=max(largest,counts[r])
            pos+=1
        total+=pairs*largest
    return total

if __name__=='__main__':
    ps=prime_list(SIEVE_LIMIT)
    table=sorted(factor_pairs(H,z,ps).items())
    for mult,allowed in ((1,5760),(3,2880)):
        small=sorted([(one(mult*q,table,ps),q) for q in ps if 13<q<limit],reverse=True)
        tail=allowed*(X//(2*W*limit)+1)
        up=sorted([n for n,q in small[:12]]+[tail]*12,reverse=True)
        print('existing modulus, largest finite individual bounds, uniform tail:',mult,small[:8],tail)
        print('bounds after adding k different primes:',[sum(up[:k]) for k in range(1,13)])
