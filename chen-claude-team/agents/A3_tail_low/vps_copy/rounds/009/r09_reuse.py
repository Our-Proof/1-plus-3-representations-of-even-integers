"""Independent quadratic-algebra and dependency-graph audit of the 3,5 dyadic families."""
from collections import Counter
from functools import cache
from hashlib import sha256
from math import gcd,isqrt
from pathlib import Path

HERE=Path(__file__).resolve().parent
H=4*10**18


def check(ok,reason):
    if not ok:
        raise ValueError(reason)


def certificate_rows(name):
    raw=(HERE/name).read_bytes()
    print(name,sha256(raw).hexdigest(),flush=True)
    for i,line in enumerate(raw.decode().splitlines(),1):
        fields=line.partition('#')[0].split()
        if fields:
            yield i,tuple(map(int,fields))


@cache
def power(t,k,n):
    # X**k in (Z/nZ)[X]/(X**2-tX+1), returned as u+vX.
    # Left-to-right powering needs only squaring and multiplication by X.
    u,v=1,0
    for bit in bin(k)[2:]:
        u,v=(u*u-v*v)%n,((2*u+t*v)*v)%n
        if bit=='1':
            u,v=(-v)%n,(u+t*v)%n
    return u,v


@cache
def prime(s):
    return s>=2 and all(s%d for d in range(2,isqrt(s)+1))


def paired(row):
    c,k,m,a,w,t=row
    n=c*2**k
    m2=2**m
    p=a*m2+1
    q=n-p
    check(c in (1,3,5) and 2<=m<=k and min(p,q)>2 and (m2-1)**2>n,'paired bounds')
    check((p-1)%m2==(q+1)%m2==0,'paired divisibility')
    check(pow(w,(p-1)//2,p)==p-1,'positive-side half order')
    check(gcd(t*t-4,q)==1,'degenerate quadratic algebra')
    check(power(t,(q+1)//2,q)==(q-1,0),'negative-side half order')
    return p,q


def mixed(n,sign,w,divisors):
    check(n>2 and n&1 and sign in (-1,1),'mixed candidate')
    check(divisors and len(set(divisors))==len(divisors),'invalid mixed divisor list')
    exponent=n-sign
    cofactor=exponent
    for s in divisors:
        check(prime(s) and cofactor%s==0,'unproven or missing divisor')
        while cofactor%s==0:
            cofactor//=s
    f=exponent//cofactor
    check((f-1)**2>n,'too small an order')
    if sign==1:
        check(pow(w,exponent,n)==1,'mixed positive terminal')
        for s in divisors:
            check(gcd(pow(w,exponent//s,n)-1,n)==1,'mixed positive remainder')
    else:
        check(gcd(w*w-4,n)==1,'mixed discriminant')
        check(power(w,exponent,n)==(1,0),'mixed negative terminal')
        for s in divisors:
            u,v=power(w,exponent//s,n)
            u-=1
            check(gcd(u*u+w*u*v+v*v,n)==1,'mixed negative norm')


def main():
    source=('lead_dyadic.tsv','r07_reuse.tsv','r07_mixed_reuse.tsv','r07_seed_reuse.tsv')
    keys=set()
    known={}
    counts=[]
    mixed_signs=Counter()
    for stage,name in enumerate(source):
        by_c=Counter()
        depths=Counter()
        fresh_q=set()
        for line,row in certificate_rows(name):
            c,k=row[:2]
            if stage==0 and c!=1:
                continue
            check(c in ((1,) if stage==0 else (3,5)) and 1<=k<=722 and c*2**k>H,'target range')
            check((c,k) not in keys,'duplicate key')
            if stage==2:
                anchor,sign,w,*divisors=row[2:]
                check(anchor in known,f'absent ancestor at line {line}')
                complement=c*2**k-anchor
                mixed(complement,sign,w,divisors)
                mixed_signs[sign]+=1
                depth=known[anchor]+1
                known.setdefault(complement,depth)
            else:
                p,q=paired(row)
                old=[known[x] for x in (p,q) if x in known]
                if stage==1:
                    check(old,f'no previously proved endpoint at line {line}')
                depth=1+min(old) if stage==1 else 0
                for x in (p,q):
                    known.setdefault(x,depth)
                fresh_q.add(q)
            keys.add((c,k))
            by_c[c]+=1
            depths[depth]+=1
        print('counts',dict(sorted(by_c.items())),'row inheritance depth',dict(sorted(depths.items())),
              'unique q in paired rows',len(fresh_q),'cumulative proved primes',len(known),flush=True)
        counts.append(by_c)
    expected={(c,k) for c in (1,3,5) for k in range(723) if c*2**k>H}
    check(keys==expected,'missing or extra keys')
    for c,lo in ((1,62),(3,61),(5,60)):
        ks=sorted(k for cc,k in keys if cc==c)
        check(ks==list(range(lo,723)),'wrong family endpoints')
        print('family',c,'exponents',ks[0],ks[-1],'count',len(ks),'lowest target',c*2**lo)
    print('mixed signs',dict(mixed_signs),'new targets',sum(n for (c,_),n in Counter(keys).items() if c in (3,5)))


if __name__=='__main__':
    main()
