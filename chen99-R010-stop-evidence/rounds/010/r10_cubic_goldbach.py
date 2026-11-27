"""Independent verification of the partial-order cubic Goldbach certificates."""
from collections import Counter
from hashlib import sha256
from math import gcd,isqrt
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent

def is_small_prime(q):
    return q>=2 and all(q%d for d in range(2,isqrt(q)+1))

def prime_from_cube(n,F,base,w):
    assert n>2 and n%2 and is_small_prime(base) and F>=base and F**3>n
    t=F
    while t%base==0:t//=base
    assert t==1 and (n-1)%F==0 and 1<w<n
    assert pow(w,n-1,n)==1
    assert gcd(pow(w,(n-1)//base,n)-1,n)==1
    # Each prime factor is 1 mod F by the order argument.  If n were
    # composite there could be exactly two factors (Fu+1)(Fv+1), u,v>=1.
    # n<F³ implies uv<=F-1, and u+v=F would force n=F³+1.
    product,s=divmod((n-1)//F,F)
    if product>=1 and s>=2:
        disc=s*s-4*product
        if disc>=0:
            d=isqrt(disc)
            if d*d==disc and (s-d)%2==0 and s>d:
                u,v=(s-d)//2,(s+d)//2
                assert u>=1 and v>=1 and (F*u+1)*(F*v+1)==n
                raise ValueError(('composite',n,F,u,v))
    return True

def verify():
    raw=(ROOT/'lead_cubic_goldbach.json').read_bytes()
    rows=json.loads(raw)
    center=json.loads((ROOT/'lead_adversarial_target.json').read_text())['n']
    want={center+2*k for k in range(-12,13)};seen=set();bases=Counter()
    for row in rows:
        assert len(row)==9 and all(type(x) is int for x in row)
        N,p,q,B,C,b,w,t,k=row
        assert N in want and N not in seen and N%2==0 and p+q==N
        assert gcd(B,C)==1 and B**3>N and C**3>N
        assert (B//2)**3<=N and (C//b)**3<=N
        assert (p-1)%B==0 and (q-1)%C==0
        assert k>=0 and (q-1)//C==((N-2)*pow(C,-1,B))%B+k*B
        assert prime_from_cube(p,B,2,w) and prime_from_cube(q,C,b,t)
        seen.add(N);bases[b]+=1
    assert seen==want and len(rows)==25
    print('SHA256',sha256(raw).hexdigest(),'targets',len(seen),'missing',len(want-seen),'duplicates',0,
          'secondary bases',dict(bases),'max stride',max(r[-1] for r in rows))
    print('closed interval endpoints',min(seen),max(seen))

if __name__=='__main__':verify()
