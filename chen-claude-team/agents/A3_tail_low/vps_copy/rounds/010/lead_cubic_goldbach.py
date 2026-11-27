"""Goldbach witnesses with a proved cube-root factor of each summand minus one."""
import argparse
import json
from math import gcd,isqrt
from pathlib import Path

from lead_smooth23 import probable_filter

HERE=Path(__file__).resolve().parent
DEST=HERE/'lead_cubic_goldbach.json'


def least_power(base,n):
    f=1
    while f**3<=n:
        f*=base
    return f


def prime_base(q):
    return q>=2 and all(q%d for d in range(2,isqrt(q)+1))


def certificate_valid(n,f,base,w):
    if n<=2 or not n%2 or not prime_base(base) or f<base or (n-1)%f or f**3<=n:
        return False
    t=f
    while t%base==0:
        t//=base
    if t!=1 or pow(w,n-1,n)!=1 or gcd(pow(w,(n-1)//base,n)-1,n)!=1:
        return False
    # Every prime divisor is 1 mod f. A composite must be exactly two such
    # primes, so (n-1)/f=u+v+f*u*v with 1<=u+v<=u*v+1<=f.
    quotient=(n-1)//f
    s=(quotient-1)%f+1
    product=(quotient-s)//f
    disc=s*s-4*product
    if product<1 or disc<0:
        return True
    root=isqrt(disc)
    return root*root!=disc or (s-root)%2!=0 or s<=root


def witness(n,f,base):
    for w in range(2,128):
        if certificate_valid(n,f,base,w):
            return w
    return None


def build(n,probable):
    if n<4 or n%2:
        raise ValueError('target must be even')
    b=least_power(2,n)
    # Avoid the fixed obstruction p=0 mod ell when q=1 mod ell.
    ell=3
    while not prime_base(ell) or (n-1)%ell==0:
        ell+=2
    c=least_power(ell,n)
    # q=1 mod c, q=n-1 mod b. Both summands then have large factored parts.
    step=b*c
    start=1+c*((n-2)*pow(c,-1,b)%b)
    for k in range(150000):
        q=start+k*step
        p=n-q
        if p<3:break
        if q<3 or not probable(q) or not probable(p):continue
        w,t=witness(p,b,2),witness(q,c,ell)
        if w is not None and t is not None:
            return [n,p,q,b,c,ell,w,t,k]
    raise ValueError(('bounded search exhausted',n))


def verify(rows,targets):
    if [row[0] for row in rows]!=list(targets):
        raise ValueError('unexpected keys')
    for n,p,q,b,c,ell,w,t,k in rows:
        if (p+q!=n or not certificate_valid(p,b,2,w) or
                not certificate_valid(q,c,ell,t)):
            raise ValueError(('invalid prime pair',n))
    print('prime-pair targets',len(rows),'bounds',rows[0][0],rows[-1][0],
          'largest stride searched among saved pairs',max(row[-1] for row in rows),flush=True)


def selftest():
    for n in range(3,501,2):
        for q in (2,3,5,7,11):
            f=q
            while (n-1)%f==0:
                if f**3>n:
                    passed=any(certificate_valid(n,f,q,w) for w in range(2,n))
                    assert passed==prime_base(n),(n,f,q)
                f*=q
    print('exhaustive cube-order comparisons through 500 passed')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--generate',action='store_true')
    ap.add_argument('--self-test',action='store_true')
    args=ap.parse_args()
    if args.self_test:
        selftest()
    else:
        center=json.loads((HERE/'lead_adversarial_target.json').read_text())['n']
        targets=range(center-24,center+25,2)
        if args.generate:
            probable=probable_filter()
            saved=[]
            partial=DEST.with_suffix('.partial.json')
            if partial.exists():
                saved=json.loads(partial.read_text())
                if saved:verify(saved,list(targets)[:len(saved)])
            for n in list(targets)[len(saved):]:
                saved.append(build(n,probable))
                tmp=partial.with_suffix('.tmp')
                tmp.write_text(json.dumps(saved,separators=(',',':'))+'\n')
                tmp.replace(partial)
            verify(saved,targets)
            partial.replace(DEST)
        else:
            verify(json.loads(DEST.read_text()),targets)
