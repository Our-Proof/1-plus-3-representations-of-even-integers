"""Replay direct prime + P2 certificates on consecutive multiples of 210."""
from collections import Counter
from functools import lru_cache
from itertools import chain
from math import gcd, isqrt, prod
from pathlib import Path
from runpy import run_path
import argparse
import hashlib
import json
import subprocess

HERE=Path(__file__).resolve().parent
PATH=HERE/'r09-ap210.json'
START=4010013724201133460
STEP=210
WIDTH=2**22
BLOCKS=8
LOOKBACK=1024

def primes_to(n):
    marks=bytearray([1])*(n+1)
    marks[:2]=b'\x00\x00'
    for p in range(2,isqrt(n)+1):
        if marks[p]:
            marks[p*p::p]=bytes((n-p*p)//p+1)
    return [p for p in range(11,n+1) if marks[p]]

def allowed_bits():
    high=WIDTH+LOOKBACK
    top=STEP*high+1
    ps=primes_to(isqrt(top//11))
    allowed=bytearray([1])*(high+1)
    allowed[0]=0
    for i,p in enumerate(ps):
        if p**3>top:break
        for j in range(i,len(ps)):
            q=ps[j]
            if p*q*q>top:break
            mod=p*q
            start=(-pow(STEP,-1,mod))%mod
            if STEP*start+1==mod:start+=mod
            assert STEP*start+1>mod
            if start<=high:
                allowed[start::mod]=bytes((high-start)//mod+1)
    return sum(int.from_bytes(allowed[k::8],'little')<<k for k in range(8))

def candidate(n):
    t=n-1
    power=0
    while not t%2:
        t//=2
        power+=1
    for a in (2,3,5,7,11):
        b=pow(a,t,n)
        if b in (1,n-1):continue
        for _ in range(power-1):
            b=b*b%n
            if b==n-1:break
        else:return False
    return True

def make(bits):
    nodes={'2':{}}
    def prove(n):
        if str(n) in nodes:return
        parts=subprocess.check_output(['factor',str(n-1)],text=True).split()[1:]
        factors=sorted(Counter(map(int,parts)).items())
        assert prod(q**e for q,e in factors)==n-1
        for q,_ in factors:prove(q)
        for a in range(2,n):
            if pow(a,n-1,n)==1 and all(gcd(pow(a,(n-1)//q,n)-1,n)==1 for q,_ in factors):
                nodes[str(n)]={'g':a,'factors':factors}
                return
        raise ValueError(n)
    blocks=[]
    full=(1<<WIDTH)-1
    for i in range(BLOCKS):
        base=START+STEP*WIDTH*i
        missing=full
        anchors=[]
        for k in range(LOOKBACK+1):
            p=base-STEP*k-1
            if not candidate(p):continue
            after=missing & ~(bits>>(k+1))
            if after==missing:continue
            prove(p)
            anchors.append(p)
            missing=after
            if not missing:break
        if missing:raise ValueError((i,missing.bit_count()))
        blocks.append(anchors)
    PATH.write_text(json.dumps({'start':START,'step':STEP,'width':WIDTH,
                                'anchors':blocks,'lucas':nodes},separators=(',',':'))+'\n')
def verify(bits):
    raw=PATH.read_bytes()
    cert=json.loads(raw)
    assert (cert['start'],cert['step'],cert['width'])==(START,STEP,WIDTH)
    blocks=cert['anchors']
    assert len(blocks)==BLOCKS
    verify_primes=run_path(str(HERE.parent/'001/r09_verify.py'))['verify_prime_table']
    verify_primes(cert['lucas'],chain.from_iterable(blocks))
    for i,anchors in enumerate(blocks):
        base=START+STEP*WIDTH*i
        missing=(1<<WIDTH)-1
        for p in anchors:
            k,rem=divmod(base-1-p,STEP)
            assert rem==0 and 0<=k<=LOOKBACK
            missing &= ~(bits>>(1+k))
        assert not missing
        print(i+1,base+STEP,base+STEP*WIDTH,len(anchors),0)
    print('nodes',len(cert['lucas']),'anchors',sum(map(len,blocks)),'covered',BLOCKS*WIDTH,
          'sha256',hashlib.sha256(raw).hexdigest())
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--generate',action='store_true')
    opt=parser.parse_args()
    bits=allowed_bits()
    if opt.generate:make(bits)
    verify(bits)
