"""Dual certificates for dyadic shifts obstructed at a small multiplier."""
import argparse
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import json
import subprocess

from lead_dyadic_neighbors import OFFSETS, certificate, decompositions, minus, plus, probable_filter
from lead_smooth23 import trace
from r07_reuse import jacobi

HERE = Path(__file__).resolve().parent
DEST = HERE / 'lead_dyadic_exceptions.json'
SMALL = tuple(n for n in range(2, 1000) if all(n%p for p in range(2,isqrt(n)+1)))
probable = probable_filter()

def small_factor(n):
    """Bounded Brent search; a failure only rejects this proposed small prime."""
    for c in (1,3,7):
        y, span = 2, 1
        while span <= 4096:
            x = y
            for _ in range(span):
                y = (y*y+c)%n
            for start in range(0,span,32):
                product = 1
                for _ in range(min(32,span-start)):
                    y = (y*y+c)%n
                    product = product*(x-y)%n
                divisor = gcd(product,n)
                if 1<divisor<n:
                    return divisor
                if divisor==n:
                    break
            if divisor==n:
                break
            span *= 2
    return None


@cache
def factors_if_easy(n):
    factors = []
    for p in SMALL:
        while n%p == 0:
            n //= p
            factors.append(p)
    if n != 1:
        if probable(n):
            factors.append(n)
        elif n.bit_length() <= 64:
            text = subprocess.check_output(['factor', str(n)], text=True)
            factors.extend(map(int, text.partition(':')[2].split()))
        else:
            divisor=small_factor(n)
            if divisor is None:
                return ()
            left=factors_if_easy(divisor)
            right=factors_if_easy(n//divisor)
            if not left or not right:
                return ()
            factors.extend(left+right)
    return tuple(factors)


@cache
def lucas(n):
    if n == 2:
        return (1, ())
    if n < 3 or n % 2 == 0 or not probable(n):
        return None
    for sign in (1,-1):
        order = n-sign
        factors = factors_if_easy(order)
        if prod(factors) != order or any(lucas(f) is None for f in set(factors)):
            continue
        for w in range(2,100):
            if sign == -1 and jacobi(w*w-4,n) != -1:
                continue
            if exact_order(n, sign*w, factors):
                return sign*w, factors
    return None


def exact_order(n, witness, factors):
    if witness > 0:
        return (prod(factors)==n-1 and pow(witness,n-1,n)==1 and
                all(gcd(pow(witness,(n-1)//f,n)-1,n)==1 for f in set(factors)))
    t = -witness
    # At every prime divisor of n, both distinct roots have full order n+1.
    # The roots belong either to the base field or its norm-one subgroup.
    return (prod(factors)==n+1 and gcd(t*t-4,n)==1 and trace(t,n+1,n)==2 and
            all(gcd(trace(t,(n+1)//f,n)-2,n)==1 for f in set(factors)))


def residual(m):
    if probable(m):
        return (1, m) if lucas(m) else None
    r = next((s for s in SMALL if m%s == 0), None)
    if r and lucas(m//r):
        return r, m//r
    return None


def build(exponents):
    rows = []
    nodes = {}
    nested = []
    def collect(p):
        if str(p) not in nodes:
            w, factors = lucas(p)
            nodes[str(p)] = [w, factors]
            for f in set(factors):
                collect(f)
    for a in exponents:
        pending = {u for u in OFFSETS if not decompositions(a,u)}
        if a >= 96:
            from lead_generic_crt import build as build_crt
            for u in sorted(pending):
                nested.append([a,u,build_crt((1<<a)+u)])
            continue
        i = a//2+2
        unit = 1 << i
        for d in range(1, 1<<18):
            if not pending:
                break
            for e in (-1,1):
                p = (1<<a)-d*unit+e
                if p <= 2 or not probable(p):
                    continue
                good = []
                for u in sorted(pending):
                    match = residual(d*unit+u-e)
                    if match:
                        good.append((u,*match))
                if not good:
                    continue
                w = certificate(p,e)
                if w is None:
                    continue
                for u,r,q in good:
                    collect(q)
                    rows.append((a,u,d,e,w,r,q))
                    pending.remove(u)
        if pending:
            raise ValueError(('search limit',a,pending))
    return {'rows':rows, 'lucas':nodes, 'nested':nested}


def verify(data, exponents):
    nodes = data['lucas']
    accepted = {2}
    for n in sorted(map(int,nodes)):
        if n == 2:
            continue
        w, fs = nodes[str(n)]
        if any(f not in accepted for f in fs) or not exact_order(n,w,fs):
            raise ValueError(('invalid Lucas node',n))
        accepted.add(n)
    expected = {(a,u) for a in exponents for u in OFFSETS if not decompositions(a,u)}
    for a,u,cert in data.get('nested',[]):
        from lead_generic_crt import verify as verify_crt
        expected.remove((a,u))
        if cert['n'] != (1<<a)+u:
            raise ValueError(('mismatched nested target',a,u))
        verify_crt(cert)
    for a,u,d,e,w,r,q in data['rows']:
        expected.remove((a,u))
        unit = 1 << (a//2+2)
        n = (1<<a)+u
        p = n-r*q
        if (p!=(1<<a)-d*unit+e or min(p,q)<=2 or q not in accepted or
                (r!=1 and r not in SMALL) or (unit-1)**2<=p or e not in (-1,1)):
            raise ValueError(('invalid decomposition',a,u))
        if not (plus(p,2,w) if e==1 else minus(p,2,w)):
            raise ValueError(('invalid signed certificate',a,u))
    if expected:
        raise ValueError(('missing cases',len(expected)))
    count = len(data['rows']) + len(data.get('nested',[]))
    print('verified exceptional targets',count,'direct Lucas nodes',len(nodes),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sample',action='store_true')
    parser.add_argument('--sample-large',action='store_true')
    parser.add_argument('--generate',action='store_true')
    args=parser.parse_args()
    sample=args.sample or args.sample_large
    exponents=(382,) if args.sample_large else ((62,63) if args.sample else range(62,383))
    if args.generate or sample:
        data=build(exponents)
        verify(data,exponents)
        if sample:
            print('verified keys',[(r[0],r[1]) for r in data['rows']+data['nested']])
        else:
            tmp=DEST.with_suffix('.tmp')
            tmp.write_text(json.dumps(data,separators=(',',':'))+'\n')
            tmp.replace(DEST)
    else:
        verify(json.loads(DEST.read_text()),exponents)
