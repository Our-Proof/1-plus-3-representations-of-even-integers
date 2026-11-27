"""Replay all base, inherited, mixed and targeted witnesses, including coverage."""
from math import gcd,isqrt
from pathlib import Path
from r07_dyadic import check_row,lucas_trace

HERE=Path(__file__).resolve().parent
H=4*10**18


def rows(file):
    for line in (HERE/file).read_text().splitlines():
        line=line.partition('#')[0].strip()
        if line:yield tuple(map(int,line.split()))


def mixed_proof(n,sign,w,primes):
    if n<3 or n%2==0 or sign not in (-1,1):
        raise ValueError("invalid complementary prime")
    E=n-sign
    rem=E
    F=1
    if not primes or len(primes)!=len(set(primes)):
        raise ValueError("empty or duplicate factor list")
    for s in primes:
        if s<2 or any(s%j==0 for j in range(2,isqrt(s)+1)) or rem%s:
            raise ValueError("unproven divisor")
        while rem%s==0:
            rem//=s;F*=s
    if (F-1)**2<=n:raise ValueError("insufficient known factor product")
    if sign==1:
        if pow(w,E,n)!=1 or any(gcd(pow(w,E//s,n)-1,n)!=1 for s in primes):
            raise ValueError("multiplicative order")
    else:
        if gcd(w*w-4,n)!=1 or lucas_trace(E,w,n)!=2:
            raise ValueError("quadratic order terminal trace")
        for s in primes:
            if gcd(lucas_trace(E//s,w,n)-2,n)!=1:
                raise ValueError("quadratic order at a primary divisor")


def verify():
    known=set();included=set()
    for row in rows('lead_dyadic.tsv'):
        c,k,*_=row
        if c==1:
            if (c,k) in included:raise ValueError('original duplicate')
            known.update(check_row(*row));included.add((c,k))
    if included!={(1,k) for k in range(62,723)}:raise ValueError('original range')
    original=len(known)
    positive={p for p in known if p%4==1}
    negative=known-positive
    direct=[(c,k) for c in (3,5) for k in range((H//c).bit_length(),723)
            if any((c<<k)-p in negative for p in positive)]
    if direct:raise ValueError(('unexpected old-old pair',direct))
    stages=[]
    for file,mixed,inherited in (('r07_reuse.tsv',False,True),
                                  ('r07_mixed_reuse.tsv',True,True),
                                  ('r07_seed_reuse.tsv',False,False)):
        count={3:0,5:0};seeds=set()
        for row in rows(file):
            c,k,*other=row
            if c not in count or (c,k) in included:raise ValueError('invalid target')
            if mixed:
                anchor,sign,w,*primes=other
                if anchor not in known:raise ValueError('unverified inherited anchor')
                new=(c<<k)-anchor
                mixed_proof(new,sign,w,primes)
                known.add(new)
            else:
                p,q=check_row(*row)
                if inherited and not ({p,q}&known):raise ValueError('no inherited endpoint')
                if not inherited:seeds.add(q)
                known.update((p,q))
            included.add((c,k));count[c]+=1
        stages.append((file,count,len(seeds)))
    required={(c,k) for c in (3,5) for k in range((H//c).bit_length(),723)}
    actual={(c,k) for c,k in included if c!=1}
    if actual!=required:
        raise ValueError(('missing', sorted(required-actual),'extra', sorted(actual-required)))
    print('verified original unique anchors:',original)
    for stage in stages:print(*stage)
    print('complete additional targets:',len(actual))


if __name__=='__main__':
    verify()
