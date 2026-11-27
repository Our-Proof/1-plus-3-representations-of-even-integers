"""Lower-bound true three-prime products that survive every congruence at W=15015."""
from bisect import bisect_right
from fractions import Fraction
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1] / '006'))
from r02_masks import Q, W, complement_axis, axis_sum, prime_list, SIEVE_LIMIT
from math import prod


def pi_floor(x, primes):
    if x<=SIEVE_LIMIT:
        return bisect_right(primes,x)
    k=x.bit_length()-1
    u=Fraction(x-(1<<k),x+(1<<k))
    upper=k*Fraction(693148,10**6)+2*sum(u**j/j for j in (1,3,5,7,9))
    upper+=2*u**11/(11*(1-u*u))
    return int(x/(upper-Fraction(1,2)))


def lower_boxes(H,z,den,ps):
    ratio=Fraction(den+1,den)
    cap=0
    edge=z**3*ratio**3
    while edge*ratio<=H:
        edge*=ratio
        cap+=1
    assert edge<=H
    edge=Fraction(z)
    pop=[]; amap=[]; previous=bisect_right(ps,z)
    for i in range(cap+1):
        edge*=ratio
        end=(edge.numerator-1)//edge.denominator
        total=max(previous,pi_floor(end,ps))
        pop.append(total-previous)
        if edge**3<=H:
            assert end<SIEVE_LIMIT
            amap.append(ps[previous:total])
        previous=total
    pref=[0]
    for c in pop: pref.append(pref[-1]+c)
    eligible=[]
    for i,ap in enumerate(amap):
        pairs=0
        for j in range(i+1,(cap-i)//2+1):
            last=cap-i-j
            pairs+=pop[j]*(pop[j]+1)//2
            pairs+=pop[j]*(pref[last+1]-pref[j+1])
        eligible.append(pairs)
    eligible.append(0)
    prefix=[]
    for i,ap in enumerate(amap):
        prefix.extend(ap)
        assert eligible[i]>=eligible[i+1]
        yield prefix,eligible[i]-eligible[i+1]


def bin_minima(ap):
    table=[0]*prod(q-1 for q in Q)
    for p in ap:
        cell=0
        for q in Q: cell=cell*(q-1)+p%q-1
        table[cell]+=1
    sizes=[q-1 for q in Q]
    for i in range(len(Q)): table=complement_axis(table,sizes,i)
    out={}
    def visit(v,labels,prev,divisor):
        D=W//prod(labels)
        minimum,rem=divmod(min(v),divisor)
        assert rem==0
        out[D]=minimum
        for i,q in enumerate(labels):
            if q>prev:
                visit(axis_sum(v,[p-1 for p in labels],i),labels[:i]+labels[i+1:],q,divisor*(q-2))
    visit(table,Q,0,1)
    return out


if __name__=='__main__':
    H,z,den=map(int,sys.argv[1:4]); ps=prime_list(SIEVE_LIMIT)
    out={}
    for ap,pairs in lower_boxes(H,z,den,ps):
        for D,count in bin_minima(ap).items(): out[D]=out.get(D,0)+pairs*count
    for D,v in sorted(out.items()):print(D,v)
