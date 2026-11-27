"""Find a handful of prime tests for any specified even target and audit all wheel residues."""
from math import gcd
from r05_local import multiplicities
import argparse

W=15015
SLOTS=6000
MASK=(1<<SLOTS)-1
OMEGA=multiplicities(2*SLOTS+3)
BAD=sum(1<<j for j in range(SLOTS) if OMEGA[3+2*j]>2)
units=[int(gcd(i,W)==1) for i in range(W)]
wheel=sum(x<<i for i,x in enumerate(units))
wheel|=wheel<<W
prefix=[0]
for u in units*2:prefix.append(prefix[-1]+u)


def starts(bits,n):
    length=1
    while 2*length<=n:
        bits&=bits>>length
        length*=2
    return bits&(bits>>(n-length))


def wheel_limits(n,cap):
    v=sum(1<<j for j in range(W) if 1<=prefix[j+n]-prefix[j]<=cap)
    return v|(v<<W)


def rows(s,n,pop):
    shift=(3-s)*pow(2,-1,W)%W
    possible=(wheel>>shift)&MASK
    windows=starts(MASK&~(possible&BAD),n)&(pop>>shift)
    chosen=[]
    while windows:
        j=(windows&-windows).bit_length()-1
        chosen.append(j)
        windows>>=j+n+862
        windows<<=j+n+862
    return chosen


def narrow_window(possible,n=18,cap=5):
    choices=starts(MASK&~(possible&BAD),n)
    segment=(1<<n)-1
    while choices:
        j=(choices&-choices).bit_length()-1
        size=((possible>>j)&segment).bit_count()
        if 1<=size<=cap:return j
        choices&=choices-1
    return None


def exclusions(p):
    return [MASK^sum(1<<j for j in range(i,SLOTS,p)) for i in range(p)]


def refine_all():
    unresolved=[(wheel>>((3-s)*pow(2,-1,W)%W))&MASK for s in range(W)]
    stages=[(None,548),(17,246),(19,53),(23,13),(29,8),(31,2),(37,1),(41,0)]
    for p,expected in stages:
        old=unresolved
        active=old if p is None else (bits&v for v in exclusions(p) for bits in old)
        unresolved=[bits for bits in active if narrow_window(bits) is None]
        assert len(unresolved)==expected
        print('18 slots / 5 tests; prime, unresolved branches',p,len(unresolved))


def exhaustive():
    for n,cap,expected in [(10,1,2),(11,2,3),(13,3,3),(17,6,1)]:
        pop=wheel_limits(n,cap)
        least=min(len(rows(s,n,pop)) for s in range(W))
        assert least==expected
        print('odd slots, maximum prime tests per window, universally available separated windows',n,cap,least)
    refine_all()


def point(target):
    assert target%2==0 and target>12016
    for n,cap in ((10,1),(13,3),(17,6)):
        j=rows(target%W,n,wheel_limits(n,cap))[0]
        ds=[3+2*k for k in range(j,j+n)]
        ds=[d for d in ds if gcd(target-d,W)==1]
        assert 1<=len(ds)<=cap and all(1<=OMEGA[d]<=2 for d in ds)
        print('odd slots, eligible offsets, integer primality tests',n,ds,[target-d for d in ds])
    if target>12042:
        bits=(wheel>>((3-target)*pow(2,-1,W)%W))&MASK
        for p in (None,17,19,23,29,31,37,41):
            if p:
                bits&=exclusions(p)[(target-3)*pow(2,-1,p)%p]
            j=narrow_window(bits)
            if j is not None:
                ds=[3+2*k for k in range(j,j+18) if (bits>>k)&1]
                assert 1<=len(ds)<=5 and all(1<=OMEGA[d]<=2 for d in ds)
                print('18 slots, final auxiliary prime, offsets, tests',p,ds,[target-d for d in ds])
                break
        else:raise AssertionError('all wheel branches were exhausted')


if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('--point',type=int)
    opt=args.parse_args()
    if opt.point is None:exhaustive()
    else:point(opt.point)
