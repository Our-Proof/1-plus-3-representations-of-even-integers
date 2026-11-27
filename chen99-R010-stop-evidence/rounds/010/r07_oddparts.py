"""Independent algebraic verification and strict exponent endpoints for all odd parts 7..31."""
from hashlib import sha256
from math import gcd,isqrt
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'009'))
from r09_reuse import power
H=4*10**18
LIMIT=2**433
COEFF=range(7,32,2)

def expected():
    result={}
    for c in COEFF:
        ks=[k for k in range(1,434) if H<c*2**k<LIMIT]
        if not (ks==list(range(ks[0],ks[-1]+1)) and c*2**(ks[0]-1)<=H and c*2**(ks[-1]+1)>=LIMIT):
            raise ValueError(('boundary',c))
        result[c]=ks
    return result

def main(path):
    ex=expected()
    seen=set();plus=set();minus=set()
    raw=path.read_bytes()
    for lineno,line in enumerate(raw.decode().splitlines(),1):
        if not line.strip():continue
        c,k,m,a,w,t=map(int,line.split())
        target=c<<k
        if c not in ex or k not in ex[c] or (c,k) in seen:
            raise ValueError(('unexpected target',lineno))
        if a<=0 or not 2<=m<=k:
            raise ValueError(('invalid factor bound',lineno))
        u=2**m
        p=a*u+1;q=target-p
        if not (2<p<target and 2<q<target and p%u==1 and q%u==u-1 and (u-1)**2>target):
            raise ValueError(('pair shape',lineno))
        if pow(w,(p-1)//2,p)!=p-1:
            raise ValueError(('positive half power',lineno))
        if gcd(t*t-4,q)!=1 or power(t,(q+1)//2,q)!=(q-1,0):
            raise ValueError(('negative half power in the quadratic algebra',lineno))
        plus.add(p);minus.add(q);seen.add((c,k))
    if seen!={(c,k) for c,ks in ex.items() for k in ks}:
        raise ValueError('missing targets')
    print('SHA256',sha256(raw).hexdigest())
    for c,ks in ex.items():print('c, inclusive exponents and count',c,ks[0],ks[-1],len(ks))
    print('rows, distinct positive/negative endpoints, distinct primes',len(seen),len(plus),len(minus),len(plus|minus))
    print('minimum and maximum targets',min(c<<k for c,k in seen),max(c<<k for c,k in seen))
def small_check():
    accepted=rejected=0
    for q in range(3,3000,4):
        u=(q+1)&-(q+1)
        if (u-1)**2<=q:continue
        ok=any(gcd(t*t-4,q)==1 and power(t,(q+1)//2,q)==(q-1,0)
               for t in range(3,min(q+1,40)))
        ref=all(q%d for d in range(2,isqrt(q)+1))
        if ok:
            assert ref
            accepted+=1
        elif not ref:
            rejected+=1
    print('small certified primes and composites rejected by ring test',accepted,rejected)
if __name__=='__main__':
    if '--small' in sys.argv:
        small_check()
    elif '--bounds' in sys.argv:
        print([(c,ks[0],ks[-1],len(ks)) for c,ks in expected().items()])
        print(sum(map(len,expected().values())))
    else:
        main(Path(sys.argv[1]) if len(sys.argv)>1 else HERE/'lead_oddparts.tsv')
