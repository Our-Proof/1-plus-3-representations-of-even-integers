"""Independent unit-class histograms and exhaustive divisibility-mask audit."""
from bisect import bisect_right
from collections import defaultdict
from itertools import combinations
from math import gcd,prod
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'005'))
from r02_conditioned import factor_pairs, prime_list, SIEVE_LIMIT

A,B,Z=4*10**18,401*10**16,40000
primes=prime_list(SIEVE_LIMIT)
threshold=int(sys.argv[1]) if len(sys.argv)>1 else 19
assert threshold in (17,19)
base=prod(p for p in primes if p<=threshold and p!=3)
aux=tuple(p for p in primes if threshold<p<=89)
pairs=sorted(factor_pairs(B,Z,primes).items())
start=bisect_right(primes,Z)
vertices=[(bisect_right(primes,u),n) for u,n in pairs]

def envelope(d, minimum):
    # Nonunit residue classes are omitted from the histogram from the start.
    nunit=sum(gcd(r,d)==1 for r in range(d))
    counts=[0]*d; hist=defaultdict(int,{0:nunit}); bottom=top=cost=0
    j=start
    for end,n in vertices:
        while j<end:
            r=primes[j]%d; j+=1
            old=counts[r];counts[r]+=1
            hist[old]-=1;hist[old+1]+=1
            if old==bottom and not hist[old]:bottom+=1
            if old==top:top+=1
        cost+=n*(bottom if minimum else top)
    return cost

initial=envelope(3,False)
singles={q:envelope(3*q,True) for q in aux}
doubles={(q,r):envelope(3*q*r,False) for q,r in combinations(aux,2)}
caps=defaultdict(int);nmask=0
for bits in range(1<<len(aux)):
    selected=tuple(q for j,q in enumerate(aux) if bits>>j&1)
    modulus=base*prod(selected)
    if B//modulus==(A-1)//modulus:continue
    nmask+=1
    active=[q for q in aux if q not in selected]
    body=best=initial
    for j,r in enumerate(active):
        body+=sum(doubles[q,r] for q in active[:j])-singles[r]
        best=min(best,body)
    maximum=47 if threshold==19 else 29
    key=selected[0] if selected and selected[0]<=maximum else 0
    caps[key]=max(caps[key],best)
if threshold==17:
    print(nmask,sorted(caps.items()))
    assert nmask==24485 and caps=={0:5556626632137421,19:5945757290816051,
                                  23:5818774211721566,29:5651385378625854}
    raise SystemExit
lower=[5536231312557184,6182790702400640,6081250909389952,6055906638808192,
       5995508042253440,5964896577160320,5951617271694464,5928204929057920]
quartic=21416854202
nets=[]
for extra,low in zip((0,23,29,31,37,41,43,47),lower):
    nets.append(low-quartic-caps[extra])
    print(extra,low,caps[extra],nets[-1])
count=lambda v:B//v-(A-1)//v
print(nmask,base,count(base),count(base*3),count(base)-count(base*3),min(nets))
assert (nmask,count(base)-count(base*3),min(nets))==(8713,2061921567,25114429741642)
