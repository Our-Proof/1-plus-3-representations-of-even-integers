"""Independent packed CRT transform: residue zero represents a wildcard."""
from array import array
from bisect import bisect_right
from math import prod
import sys
from r02_masks import Q, W, factor_pairs, prime_list, SIEVE_LIMIT


def axis_rotations():
    rotations=[]
    for axis, q in enumerate(Q):
        stride=prod(Q[axis+1:])
        outer=prod(Q[:axis])
        row=[]
        for shift in range(1,q):
            left=(q-shift)*stride*4
            right=shift*stride*4
            wrap=int.from_bytes((bytes(left)+b'\xff'*right)*outer,'little')
            keep=int.from_bytes((b'\xff'*left+bytes(right))*outer,'little')
            row.append((keep,wrap,right*8,left*8))
        rotations.append(row)
    return rotations


def packed_bounds(table, primes, z):
    groups={}
    idx=[]
    for s in range(W):
        cell=0
        D=1
        for q in Q:
            r=s%q
            cell=cell*q+r
            if r==0:
                D*=q
        groups.setdefault(D,[]).append(cell)
        idx.append(cell)
    rotations=axis_rotations()
    counts=array('I',[0])*W
    assert counts.itemsize==4 and sys.byteorder=='little'
    assert len(primes)<1<<32
    pos=bisect_right(primes,z)
    sums={D:0 for D in groups}
    maxima={}
    for x,pairs in sorted(table.items()):
        old=pos
        while pos<len(primes) and primes[pos]<=x:
            counts[idx[primes[pos]%W]]+=1
            pos+=1
        if pos!=old or not maxima:
            v=int.from_bytes(counts.tobytes(),'little')
            for row in rotations:
                v=sum(((v&keep)<<a) | ((v&wrap)>>b) for keep,wrap,a,b in row)
            out=array('I')
            out.frombytes(v.to_bytes(4*W,'little'))
            maxima={D:max(out[i] for i in cells) for D,cells in groups.items()}
        for D,m in maxima.items():
            sums[D]+=pairs*m
    return sums


if __name__=='__main__':
    H,z=map(int,sys.argv[1:3]);ps=prime_list(SIEVE_LIMIT)
    values=packed_bounds(factor_pairs(H,z,ps),ps,z)
    for D,U in sorted(values.items()): print(D,W//D,U)
