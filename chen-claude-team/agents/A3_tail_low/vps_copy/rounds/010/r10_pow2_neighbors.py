"""Exact Lucas certificate for 50 even neighbors of 2**62 and 2**63.

Generation may use a probable-prime filter and coreutils factor. Verification
uses only integers, gcd, pow, and recursion from the prime 2.
"""
from functools import cache
from hashlib import sha256
from math import gcd, isqrt, prod
from pathlib import Path
from subprocess import check_output
import json
import sys

DEST=Path(__file__).with_suffix('.json')
WANT={2**k+d for k in (62,63) for d in range(-24,25,2)}

def probable(n):
    if n<2:return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0:return n==p
    t,s=n-1,0
    while t%2==0:t//=2;s+=1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        if a%n==0:continue
        v=pow(a,t,n)
        if v in (1,n-1):continue
        for _ in range(s-1):
            v=v*v%n
            if v==n-1:break
        else:return False
    return True

def generate():
    nodes={'2':[0,[]]}
    @cache
    def prove(n):
        if n==2:return
        assert n>2 and n%2
        words=check_output(['factor',str(n-1)],text=True).split()
        assert words[0]==str(n-1)+':'
        fs=list(map(int,words[1:]));assert prod(fs)==n-1
        for p in set(fs):prove(p)
        w=next(a for a in range(2,20000) if pow(a,n-1,n)==1 and
               all(gcd(pow(a,(n-1)//p,n)-1,n)==1 for p in set(fs)))
        nodes[str(n)]=[w,fs]
    anchors=[p for p in range(3,10000,2) if all(p%d for d in range(3,isqrt(p)+1,2))]
    rows=[]
    for n in sorted(WANT):
        for p in anchors:
            q=n-p
            if probable(q):
                prove(p);prove(q)
                rows.append([n,p,q]);break
        else:raise ValueError(('no witness',n))
    bundle={'rows':rows,'nodes':nodes}
    verify(bundle)
    temp=DEST.with_suffix('.tmp')
    temp.write_text(json.dumps(bundle,sort_keys=True,separators=(',',':'))+'\n')
    temp.replace(DEST)

def verify(bundle):
    nodes=bundle['nodes'];rows=bundle['rows']
    checked=set()
    @cache
    def prime(n):
        if n==2:
            assert nodes[str(n)]==[0,[]]
            checked.add(n);return
        w,fs=nodes[str(n)]
        assert n>2 and n%2 and 1<w<n and fs and all(2<=p<n for p in fs)
        assert prod(fs)==n-1
        for p in set(fs):prime(p)
        assert pow(w,n-1,n)==1
        assert all(gcd(pow(w,(n-1)//p,n)-1,n)==1 for p in set(fs))
        checked.add(n)
    seen=set()
    for n,p,q in rows:
        assert n in WANT and n not in seen and p+q==n and p>=2 and q>=2
        prime(p);prime(q);seen.add(n)
    assert seen==WANT and len(rows)==50 and checked==set(map(int,nodes))
    print('verified targets',len(rows),'prime nodes',len(checked),'max small anchor',max(row[1] for row in rows),
          'least/largest',min(seen),max(seen),flush=True)

if __name__=='__main__':
    if '--generate' in sys.argv:generate()
    raw=DEST.read_bytes();verify(json.loads(raw))
    print('sha256',sha256(raw).hexdigest(),flush=True)
