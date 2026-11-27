"""Construct a prime-plus-two-primes witness via two nested powers of two."""
import argparse
import json
from math import gcd
from pathlib import Path

from lead_neighbor_exceptions import certificate, exact_order, lucas, minus, plus, probable

HERE = Path(__file__).resolve().parent
DEST = HERE / 'lead_generic_crt.json'
EXAMPLES = (10**105 + 2**107 + 10,
            int((HERE/'r05_anchor_obstruction.txt').read_text().splitlines()[0].split()[1]))


def prime_tree(root):
    tree = {}
    def collect(n):
        if str(n) in tree:
            return
        w, factors = lucas(n)
        tree[str(n)] = [w, factors]
        for f in set(factors):
            collect(f)
    collect(root)
    return tree


def build(n):
    if n < 4 or n % 2:
        raise ValueError('target must be even and at least four')
    i = n.bit_length()//2+2
    j = i//2+8
    big, small = 1 << i, 1 << j
    for stride in range(2048):
        for e in (1,-1):
            for s in (-1,1):
                residue = (s*(n-e)) % small
                r = stride*small+residue
                if r < 3 or gcd(r,n) != 1 or not probable(r) or not lucas(r):
                    continue
                start = ((n-e)*pow(r,-1,big)) % big
                assert start%small == s%small
                cap = min((small-1)**2,(n-2)//r+1)
                for q in range(start,cap,big):
                    if q<=2 or not probable(q):
                        continue
                    p = n-r*q
                    if not probable(p):
                        continue
                    w = certificate(p,e)
                    t = certificate(q,s)
                    if w and t:
                        return dict(n=n,r=r,q=q,p=p,i=i,j=j,e=e,s=s,w=w,t=t,tree=prime_tree(r))
    raise ValueError(('finite search exhausted',n))


def verify(cert):
    n,r,q,p,i,j,e,s,w,t = (cert[k] for k in ('n','r','q','p','i','j','e','s','w','t'))
    if n!=p+r*q or n%2 or min(p,q,r)<=2 or min(i,j)<1:
        raise ValueError('invalid decomposition')
    accepted = {2}
    for atom in sorted(map(int,cert['tree'])):
        if atom==2:
            continue
        g, factors=cert['tree'][str(atom)]
        if any(f not in accepted for f in factors) or not exact_order(atom,g,factors):
            raise ValueError(('invalid small-factor proof',atom))
        accepted.add(atom)
    if r not in accepted:
        raise ValueError('missing prime factor')
    for atom,k,sign,witness in ((p,i,e,w),(q,j,s,t)):
        unit=1<<k
        if (sign not in (1,-1) or (atom-sign)%unit or (unit-1)**2<=atom or
                not (plus(atom,2,witness) if sign==1 else minus(atom,2,witness))):
            raise ValueError(('invalid signed proof',atom))
    print('verified target',n,'small factor',r,'large factor',q,'prime addend',p,flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--generate',action='store_true')
    args=ap.parse_args()
    if args.generate:
        examples=[]
        for n in EXAMPLES:
            cert=build(n)
            verify(cert)
            examples.append(cert)
        tmp=DEST.with_suffix('.tmp')
        tmp.write_text(json.dumps(examples,separators=(',',':'))+'\n')
        tmp.replace(DEST)
    else:
        examples=json.loads(DEST.read_text())
        if [c['n'] for c in examples]!=list(EXAMPLES):
            raise ValueError('target mismatch')
        for cert in examples:
            verify(cert)
