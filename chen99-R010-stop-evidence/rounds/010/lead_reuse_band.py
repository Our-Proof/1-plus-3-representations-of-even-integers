"""Verify translated Chen windows using published prime anchors and local quotient sieves."""
import argparse
import json
from hashlib import sha256
from math import isqrt
from pathlib import Path
from runpy import run_path

HERE=Path(__file__).resolve().parent
SOURCE=HERE/'lead_blocks_following.json'
HASH='d245f8d6a54424b4f72e64b8b89e102228ef5989d151b2ee3b2c0a48da84a2b8'
E=4*10**18+2**31


def small_primes(limit):
    ok=bytearray([1])*(limit+1)
    ok[:2]=bytes(2)
    for p in range(2,isqrt(limit)+1):
        if ok[p]:ok[p*p::p]=bytes((limit-p*p)//p+1)
    return [p for p in range(3,limit+1,2) if ok[p]]


def prime_slice(a,b,primes):
    """Bits stored as bytes for odd values a,a+2,...,b."""
    flags=bytearray([1])*((b-a)//2+1)
    if a==1:flags[0]=0
    for p in primes:
        if p*p>b:break
        start=max(p*p,((a+p-1)//p)*p)
        if not start%2:start+=p
        if start<=b:flags[(start-a)//2::p]=bytes((b-start)//(2*p)+1)
    return flags


def allowed(a,b,primes):
    flags=prime_slice(a,b,primes)
    for p in primes:
        if p*p>b:break
        lo=max(p,(a+p-1)//p)
        if not lo%2:lo+=1
        hi=b//p
        if not hi%2:hi-=1
        if lo>hi:continue
        src=prime_slice(lo,hi,primes)
        # Every selected multiple p*q is composite and has p as its unique
        # smaller factor. Other iterations may already have marked a value.
        i=(p*lo-a)//2
        old=flags[i::p]
        assert len(old)==len(src)
        bits=int.from_bytes(old,'little')|int.from_bytes(src,'little')
        flags[i::p]=bits.to_bytes(len(src),'little')
    return flags


def verify(start_index,stop,tile):
    raw=SOURCE.read_bytes()
    assert sha256(raw).hexdigest()==HASH
    c=json.loads(raw)
    assert c['start']+c['width']*len(c['blocks'])==E
    assert 1<=start_index<=stop and tile>0
    # The second bank is used only for points genuinely missed by the last bank.
    banks=c['blocks'][-2:][::-1]
    proved=run_path(str(HERE.parent/'001'/'r08_verify.py'))['certify_primes'](c['lucas'])
    assert all(p in proved for bank in banks for p in bank)
    primes=small_primes(isqrt(E+2*stop-min(min(b) for b in banks)))
    extra=0
    for first in range(start_index,stop+1,tile):
        last=min(first+tile-1,stop)
        count=last-first+1
        miss=int.from_bytes(bytes([1])*count,'little')
        for ib,bank in enumerate(banks):
            low,high=E+2*first-max(bank),E+2*last-min(bank)
            table=int.from_bytes(allowed(low,high,primes),'little')
            for p in bank:
                miss &= ~(table >> (8*((max(bank)-p)//2)))
                if not miss:break
            if not miss:break
            if ib==0:extra+=miss.bit_count()
        if miss:
            first_miss=first+((miss&-miss).bit_length()-1)//8
            raise ValueError(('uncovered',E+2*first_miss,first_miss))
    print('checked indices',start_index,stop,'targets',E+2*start_index,E+2*stop,
          'count',stop-start_index+1,'requiring second bank',extra,'uncovered',0,flush=True)


def selftest():
    ps=small_primes(200)
    def direct(n):
        t=n;omega=0
        for p in ps:
            while t%p==0:
                t//=p;omega+=1
            if p*p>t:break
        return 1<=omega+(t>1)<=2
    for a,b in ((1,20001),(1001,1001),(10001,22003),(30001,31415)):
        assert list(allowed(a,b,ps))==[direct(n) for n in range(a,b+1,2)]
    print('local prime/product masks agree with factor counting')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--first',type=int,default=1)
    parser.add_argument('--last',type=int,default=4194304)
    parser.add_argument('--tile',type=int,default=2**20)
    parser.add_argument('--self-test',action='store_true')
    args=parser.parse_args()
    if args.self_test:selftest()
    else:verify(args.first,args.last,args.tile)
