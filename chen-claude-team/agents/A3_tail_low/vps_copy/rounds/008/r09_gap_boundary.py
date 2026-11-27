"""Exact worst subinterval deficit for a specified number of preceding prime anchors."""
from functools import cache
from math import isqrt
from sys import argv

SLOTS=862
FULL=(1<<SLOTS)-1
PAD=((1<<864)-1)^FULL


def trial_p2(n):
    for p in range(2,isqrt(n)+1):
        if n%p==0:
            q=n//p
            return all(q%d for d in range(2,isqrt(q)+1))
    return n>=2


@cache
def stats(word):
    total=prefix=low=interval=0
    for j in range(16):
        total+=4-5*((word>>j)&1)
        prefix=max(prefix,total)
        low=min(low,total)
        interval=max(interval,total-low)
    return total,prefix,total-low,interval


def deficit(mask):
    running=worst=0
    for word in memoryview((mask|PAD).to_bytes(108,'little')).cast('H'):
        total,prefix,suffix,interval=stats(word)
        worst=max(worst,interval,running+prefix)
        running=max(suffix,running+total)
    return worst


def audit(anchors):
    from sys import byteorder
    assert byteorder=='little' and 1<=anchors<=6
    bits=sum(1<<j for j in range(anchors*SLOTS) if trial_p2(3+2*j))
    shifts=[(bits>>d)&FULL for d in range((anchors-1)*SLOTS+1)]
    peak=visited=0
    witness=()

    def visit(mask,distance,path):
        nonlocal peak,visited,witness
        visited+=1
        d=deficit(mask)
        if d<=peak:
            return
        if len(path)==anchors-1:
            peak,witness=d,path
            return
        for k in range(SLOTS,0,-1):
            visit(mask|shifts[distance+k],distance+k,path+(k,))

    visit(shifts[0],0,())
    print(anchors,peak,witness,visited,flush=True)


if __name__=='__main__':
    for a in map(int,argv[1:] or [2,3]):
        audit(a)
