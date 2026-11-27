"""Use exactly one scheduled primality test, with a substitute when its first candidate is divisible by 17."""
from array import array
from fractions import Fraction as F
from collections import Counter
from math import gcd,isqrt,ceil,floor
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'009'))
from r05_scaled import W,Q,A,B,BOUND,units,assign,small_primes

def sieve_roots():
    least=array('I',[0])*Q
    masks=array('I',[0])*Q
    ps=small_primes(isqrt(BOUND))
    inverse=pow(101,-1,17)
    for start in range(3,BOUND+1,1000000):
        n=min(500000,(BOUND-start)//2+1); flag=bytearray([1])*n
        for p in ps[1:]:
            if p*p>=start+2*n:break
            j=max((-start*pow(2,-1,p))%p,(p*p-start)//2)
            if j<n:flag[j::p]=bytes((n-1-j)//p+1)
        for j,yes in enumerate(flag):
            if not yes:continue
            prime=start+2*j; cls=prime%Q
            if not least[cls]:least[cls]=prime
            b=(least[cls]-prime)*inverse%17
            if b:masks[cls]|=1<<(b-1)
    return least,masks

def solve(rows,masks,cap,colors=16):
    """Match cap independent rows to each b=1..16, returning the b chosen at each row."""
    edges=[0]*colors
    for i,(_,_,cls) in enumerate(rows):
        bs=masks[cls]&((1<<colors)-1)
        while bs:
            bit=bs&-bs;bs^=bit
            edges[bit.bit_length()-1]|=1<<i
    owner=[None]*len(rows)
    take=[0]*colors;unused=(1<<len(rows))-1
    for seed in range(colors):
        for _ in range(cap):
            queue=[seed];prev={seed:None}
            while queue:
                b=queue.pop();avail=edges[b]&unused
                if avail:
                    bit=avail&-avail;unused^=bit;idx=bit.bit_length()-1
                    while True:
                        owner[idx]=b+1;take[b]|=1<<idx
                        if b==seed:break
                        last,older=prev[b];take[b]^=1<<older;b,idx=last,older
                    break
                for other in range(colors):
                    if other in prev:continue
                    both=edges[b]&take[other]
                    if both:
                        idx=(both&-both).bit_length()-1
                        prev[other]=(b,idx);queue.append(other)
            else:return None
    assert all(v.bit_count()==cap for v in take)
    assert all(not b or masks[cls]&(1<<(b-1)) for (_,_,cls),b in zip(rows,owner))
    return owner

def group_rows(owners):
    grouped={t:[] for t in units}
    inv=pow(W,-1,101)
    for s,ts in enumerate(owners):
        for k,t in enumerate(ts):
            a=(s-t)%W
            assert gcd(a,W)==1
            for r in range(1+k,101,5):
                cls=a+W*((r-a)*inv%101)
                grouped[t].append((s,r,cls))
    assert all(len(row)==260 for row in grouped.values())
    return grouped

def run():
    owners=assign();grouped=group_rows(owners)
    least,masks=sieve_roots()
    low=(F(B-A-BOUND,101)-F(24334*(A+B),10**6*101*38**3))*100/3823
    pi=ceil(low)
    high=floor((F(B-A+BOUND,101)+F(24334*(A+B),10**6*101*38**3))*100/3821)
    print('directed prime count lower, upper',pi,high,flush=True)
    mincap=16;cases=Counter()
    for rows in grouped.values():
        assert all(least[c] for _,_,c in rows)
        cap=16
        while solve(rows,masks,cap) is None:cap-=1
        cases[cap]+=1;mincap=min(mincap,cap)
    print('number of primary residue classes per achieved substitute capacity',sorted(cases.items()))
    print('minimum total images per large prime',260+mincap)
    print('different certified targets',pi*(260+mincap))
    maxcap=max(cases)
    print('upper bound for successes, other targets in the full window',(260+maxcap)*high,(B-A)//2-(260+maxcap)*high)
    # Every intentionally preassigned query has a failure set by CRT.
    scheduled=13*20*len(units); min_per=F(B-A,2*Q*17*19).__floor__()
    print('scheduled (s,r), guaranteed failures from 19 across all 17 branches',scheduled,scheduled*17*min_per)

if __name__=='__main__':run()
