"""Replay the mixed +/- order certificates for every indicated 2^a 3^b target."""
from collections import Counter
from functools import cache
from hashlib import sha256
from math import gcd, prod
from pathlib import Path
from sys import argv

H=4*10**18
UPPER=2**433
TABLE=Path(__file__).with_name("lead_smooth23.tsv")

def expected():
    keys=set()
    for a in range(1,433):
        n=2**a
        b=0
        while n<UPPER:
            if n>H:keys.add((a,b))
            b+=1
            n*=3
    return keys

def lucas_trace(trace, power, modulus):
    # (V_j,V_{j+1}) for V_j = X^j+X^{-j}, with X+X^{-1}=trace.
    v,u=2,trace%modulus
    for bit in bin(power)[2:]:
        odd=(v*u-trace)%modulus
        if bit=='1':
            v,u=odd,(u*u-2)%modulus
        else:
            v,u=(v*v-2)%modulus,odd
    return v

def multiple(trace,k,n):
    # All multipliers arising from rad(B)|6.
    if k==1:return trace
    if k==2:return (trace*trace-2)%n
    if k==3:return trace*(trace*trace-3)%n
    if k==6:return multiple(multiple(trace,3,n),2,n)
    raise ValueError(k)

@cache
def negative(q,t,primes):
    if gcd(t*t-4,q)!=1:return False
    rad=prod(primes)
    if (q+1)%rad:return False
    def multiply(x,y):
        a,b=x
        c,d=y
        bd=b*d
        return (a*c-bd)%q,(a*d+b*c+t*bd)%q
    def ring_power(root,k):
        acc=(1,0)
        while k:
            if k&1:acc=multiply(acc,root)
            k//=2
            if k:root=multiply(root,root)
        return acc
    def norm_minus_one(root):
        a,b=root
        return (a-1)**2+t*(a-1)*b+b*b
    # Left-to-right exponentiation of x itself.  Squaring (a+b*x) uses
    # x²=t*x-1, and an optional multiply by x is only a linear update.
    a,b=1,0
    for bit in bin((q+1)//rad)[2:]:
        c=(a*a-b*b)%q
        d=(b*(2*a+t*b))%q
        a,b=((-d)%q,(c+t*d)%q) if bit=='1' else (c,d)
    root=(a,b)
    return (ring_power(root,rad)==(1,0) and
            all(gcd(norm_minus_one(ring_power(root,rad//s)),q)==1 for s in primes))

def positive(p,w,primes):
    rad=prod(primes)
    if (p-1)%rad:return False
    v=pow(w,(p-1)//rad,p)
    return pow(v,rad,p)==1 and all(gcd(pow(v,rad//s,p)-1,p)==1 for s in primes)

def run(table,orders=True):
    raw=table.read_bytes()
    want=expected()
    found=set()
    anchors=set()
    kinds=Counter()
    minimum,maximum=None,None
    for lineno,line in enumerate(raw.decode('ascii').splitlines(),1):
        words=line.partition('#')[0].split()
        if not words or words==['a','b','i','j','d','w','t']:continue
        if len(words)!=7:raise ValueError((lineno,'expected 7 fields',words))
        a,b,i,j,d,w,t=map(int,words)
        key=(a,b)
        if key not in want or key in found or not (0<=i<=a and 0<=j<=b and d>0):
            raise ValueError((lineno,'exponents or repeated target',key))
        n=(1<<a)*3**b
        base=(1<<i)*3**j
        q=d*base-1
        p=n-q
        primes=tuple(s for s,e in ((2,i),(3,j)) if e)
        if not primes or (base-1)**2<=n or min(q,p)<=2 or (p*q)%2==0 or n%base:
            raise ValueError((lineno,'basis, size or parity'))
        if (p-1)%base or (q+1)%base or gcd(t*t-4,q)!=1:
            raise ValueError((lineno,'congruence or discriminant',a,b))
        if orders and (not positive(p,w,primes) or not negative(q,t,primes)):
            raise ValueError((lineno,'order certificate',a,b))
        found.add(key)
        anchors.add(q)
        kinds[primes]+=1
        record=(n,a,b)
        minimum=record if minimum is None else min(minimum,record)
        maximum=record if maximum is None else max(maximum,record)
        if len(found)%10000==0 and '--progress' in argv:
            print('verified rows',len(found),'distinct negative proofs',negative.cache_info().misses,flush=True)
    if found!=want:raise ValueError(('uncovered targets',len(want-found),sorted(want-found)[:3]))
    print('SHA256',sha256(raw).hexdigest(),'targets',len(found),'anchors',len(anchors),
          'negative certificates',negative.cache_info().misses,'factor sets',dict(kinds),
          'full orders verified' if orders else 'KEYS ONLY; orders skipped',flush=True)
    print('smallest target and exponents',minimum,'largest target and exponents',maximum,
          'missing',len(want-found),'duplicate',0,flush=True)

def self_test():
    checked=0
    for n in (3,5,7,9,15,21,35,49,101):
        for t in range(7):
            for ps in ((2,),(3,),(2,3)):
                rad=prod(ps)
                if (n+1)%rad:continue
                v=lucas_trace(t,(n+1)//rad,n)
                via_trace=(gcd(t*t-4,n)==1 and multiple(v,rad,n)==2 and
                           all(gcd(2-multiple(v,rad//s,n),n)==1 for s in ps))
                # Forward implication uses the two-coordinate terminal equality.
                if negative(n,t,ps) and not via_trace:raise ValueError((n,t,ps))
                checked+=1
    print('small mixed-order and trace checks',checked)

if __name__=='__main__':
    if '--self-test' in argv:self_test()
    elif '--count' in argv:
        e=expected()
        print('count',len(e),'extreme exponent pairs',min(e),max(e),'max b',max(b for a,b in e))
    else:
        args=[arg for arg in argv[1:] if arg not in ('--progress','--keys-only')]
        run(Path(args[0]) if args else TABLE,'--keys-only' not in argv)
