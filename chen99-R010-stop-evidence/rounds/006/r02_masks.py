"""All 32 small-divisor masks for the smallest prime factor via exact CRT row sums."""
import sys
from bisect import bisect_right
from math import prod
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / '005'))
from r02_conditioned import factor_pairs, prime_list, SIEVE_LIMIT

Q = (3, 5, 7, 11, 13)
W = prod(Q)


def axis_sum(values, sizes, axis):
    """Sum an axis, preserving the lexicographic order of the other coordinates."""
    n = sizes[axis]
    stride = prod(sizes[axis+1:])
    block = stride*n
    if stride==1:
        return [sum(values[i:i+n]) for i in range(0,len(values),n)]
    out = []
    for start in range(0,len(values),block):
        subtotal = values[start:start+stride]
        for base in range(start+stride,start+block,stride):
            subtotal = [x+y for x,y in zip(subtotal,values[base:base+stride])]
        out.extend(subtotal)
    return out


def complement_axis(values, sizes, axis):
    n = sizes[axis]
    stride = prod(sizes[axis+1:])
    totals = axis_sum(values,sizes,axis)
    repeat = []
    for i in range(0,len(totals),stride):
        repeat.extend(totals[i:i+stride]*n)
    return [s-x for s,x in zip(repeat,values)]


def maxima(values, labels, last_removed, divisor, output):
    mask = prod(labels)
    best, rem = divmod(max(values),divisor)
    assert rem==0
    output[mask] = best
    for i,q in enumerate(labels):
        if q <= last_removed:
            continue
        marginal = axis_sum(values,[p-1 for p in labels],i)
        maxima(marginal,labels[:i]+labels[i+1:],q,divisor*(q-2),output)


def mask_bounds(table, primes, z):
    idx = [-1]*W
    for s in range(W):
        pos=0
        for q in Q:
            r=s%q
            if r==0:
                break
            pos=pos*(q-1)+r-1
        else:
            idx[s]=pos
    count = [0]*prod(q-1 for q in Q)
    pos = bisect_right(primes,z)
    sums={}
    for edge, pairs in sorted(table.items()):
        while pos<len(primes) and primes[pos]<=edge:
            cell=idx[primes[pos]%W]
            assert cell>=0
            count[cell]+=1
            pos+=1
        v=count
        for i in range(len(Q)):
            v=complement_axis(v,[q-1 for q in Q],i)
        mx={}
        maxima(v,Q,0,1,mx)
        for mask,n in mx.items():
            sums[mask]=sums.get(mask,0)+pairs*n
    return sums

if __name__=='__main__':
    H,z=map(int,sys.argv[1:3])
    p=prime_list(SIEVE_LIMIT)
    table=factor_pairs(H,z,p)
    result=mask_bounds(table,p,z)
    for mask,u in sorted(result.items()): print(W//mask,mask,u)
