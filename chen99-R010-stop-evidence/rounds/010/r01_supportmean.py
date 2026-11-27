"""Refine fixed finite Rosser support counts and their log moments by integer lanes."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'008'))
from r01_counts import prime_blocks,T,lane
from math import isqrt,comb
from collections import Counter
from functools import lru_cache
from decimal import Decimal as D,getcontext
getcontext().prec=55


@lru_cache(None)
def custom_blocks(bound,scale):
    if bound==T:return prime_blocks(scale,3)
    P=bytearray([1])*(bound+1)
    for p in range(2,isqrt(bound)+1):
        if P[p]:P[p*p::p]=bytes((bound-p*p)//p+1)
    return Counter((p**scale).bit_length()-1 for p in range(3,bound+1,2) if P[p])

def enclose(k,parity,scale=32,bound=T,effective=False):
    assert scale in (8,16,32)
    blocks=custom_blocks(bound,scale)
    power=bound**(k*scale//8)
    check=isqrt(power).bit_length()
    limit=isqrt(3**(2*scale)*power//25**(2*scale)).bit_length()
    first=min(blocks)
    assert limit+(limit-1)//first<scale*(lane-1)
    radix=1<<lane;maskall=(1<<(lane*limit))-1
    states=[1,0];marked=[0,0];rebates={};Q=1<<32
    if effective:
        for p in (3,5,7,11,13,17,19,23,29):
            if p>bound:continue
            b=(p**scale).bit_length()-1
            val=int(Q*(D(p).ln()/(p-1)-D('1e-45')))
            rebates[b]=rebates.get(b,0)+val
        countbits=(limit+(limit-1)//first+scale-1)//scale+1
        assert countbits+sum(rebates.values()).bit_length()<lane-1
    for b,n in sorted(blocks.items(),reverse=True):
        dest=states[:];active=effective and (any(marked) or b in rebates)
        mdest=marked[:] if active else marked
        for j in range(1,min(n,(limit-1)//b)+1):
            C=comb(n,j)
            W=comb(n-1,j-1)*rebates.get(b,0) if active else 0
            for p in range(2):
                f=(p+j)%2;last=j if f==parity else j-1
                cut=limit-j*b
                if last:cut=min(cut,check-(last+2)*b)
                if cut<=0:continue
                mask=(1<<(lane*cut))-1
                src=states[p]&mask
                dest[f]+=(src*C)<<(lane*j*b)
                if active:
                    ms=marked[p]&mask
                    mdest[f]+=(ms*C+src*W)<<(lane*j*b)
        states=[x&maskall for x in dest]
        if active:marked=[x&maskall for x in mdest]
    # Each actual retained subset is counted in its floor-label lane.  The
    # actual log(e) is <= (B+#prime factors)log(2)/scale, and # <= B/min label.
    total=sum(states);cap=D(k)*D(bound).ln()/16+(D(3)/25).ln()+D('1e-30')
    C=M=0;mom=D(0); logunit=D(2).ln()/scale+D('1e-40')
    for B in range(limit):
        count=(total>>(lane*B))%(radix)
        C+=count;mom+=count*min(cap,(B+B//first)*logunit)
    assert C==total%(radix-1)
    if effective:
        assert cap>D(sum(rebates.values()))/Q
        Rsum=sum(marked)%(radix-1)
        assert 0<=Rsum<=C*sum(rebates.values())
        mom-=D(Rsum)/Q
        assert mom>=0
    return C,min(D(1),mom/(C*cap)+D('1e-25'))

if __name__=='__main__':
    from argparse import ArgumentParser
    P=ArgumentParser();P.add_argument('levels',type=int,nargs='+')
    P.add_argument('--T',type=int,default=T);P.add_argument('--scale',type=int,default=32);P.add_argument('--effective',action='store_true')
    args=P.parse_args()
    for k in args.levels:
        u,fu=enclose(k,1,args.scale,args.T,args.effective);d,fd=enclose(k,0,args.scale,args.T,args.effective)
        print(k,u,fu,d,fd,flush=True)
