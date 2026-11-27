"""A finite unconditional prime-residue covering for N = d + 101 p."""
import argparse
from fractions import Fraction as F
from math import ceil,gcd,isqrt

W=15015
Q=101*W
A=4*10**18
B=401*10**16
BOUND=108763933
units=[s for s in range(W) if gcd(s,W)==1]
unitbits=sum(1<<s for s in units)
mask=(1<<W)-1


def small_primes(limit):
    b=bytearray([1])*(limit+1)
    b[0:2]=b'\x00\x00'
    for p in range(2,isqrt(limit)+1):
        if b[p]: b[p*p::p]=bytes((limit-p*p)//p+1)
    return [p for p in range(2,limit+1) if b[p]]


def verify_representatives():
    primes=small_primes(isqrt(BOUND))
    done=bytearray(Q);total=0;largest=0
    for start in range(3,BOUND+1,1000000):
        n=min(500000,(BOUND-start)//2+1);b=bytearray([1])*n
        for p in primes[1:]:
            if p*p>=start+2*n:break
            j=max(((-start)*pow(2,-1,p))%p,(p*p-start)//2)
            if j<n:b[j::p]=bytes((n-1-j)//p+1)
        for j,yes in enumerate(b):
            if not yes:continue
            v=start+2*j;r=v%Q
            if not done[r] and gcd(r,Q)==1:
                done[r]=1; total+=1;largest=v
    assert (total,largest)==(576000,BOUND)
    print('unit residues covered, largest least odd prime',total,largest,flush=True)


def assign():
    # An edge means both the scaled prime residue t and d=s-t are units modulo W.
    neighbors={t:((unitbits<<t)|(unitbits>>(W-t)))&mask for t in units}
    chosen={t:0 for t in units};owners=[[] for _ in range(W)]
    available=mask
    for t0 in units:
        for _ in range(13):
            stack=[t0];pre={t0:None};visited_s=0
            while stack:
                t=stack.pop();edges=neighbors[t]&~chosen[t];can=edges&available
                if can:
                    bit=can&-can;s=bit.bit_length()-1
                    if len(owners[s])==4:available^=bit
                    while True:
                        owners[s].append(t);chosen[t]|=1<<s
                        if t==t0:break
                        last,old=pre[t];owners[old].remove(t);chosen[t]^=1<<old
                        t,s=last,old
                    break
                fresh=edges&~visited_s;visited_s|=edges
                while fresh:
                    bit=fresh&-fresh;fresh^=bit;s=bit.bit_length()-1
                    for u in owners[s]:
                        if u not in pre:
                            pre[u]=(t,s);stack.append(u)
            else:raise AssertionError(('unmatched source',t0))
    for t in units:
        assert chosen[t].bit_count()==13 and chosen[t]&~neighbors[t]==0
    assert sum(map(len,owners))==13*len(units)
    for s,ts in enumerate(owners):
        assert len(ts)==len(set(ts))<=5
        assert all(chosen[t]&(1<<s) and gcd(s-t,W)==1 for t in ts)
    print('integral assignments, max queries per target',sum(map(len,owners)),max(map(len,owners)),flush=True)
    return owners


def representative(s,t,r):
    a=(s-t)%W;a+=W*((r-a)*pow(W,-1,101)%101)
    assert gcd(a,Q)==1
    ps=small_primes(isqrt(BOUND))
    for v in range(a,BOUND+1,Q):
        if v>1 and v%2 and all(v%p for p in ps if p*p<=v):return v
    raise AssertionError('missing reduced class')


def main():
    args=argparse.ArgumentParser()
    args.add_argument('--verify-prime-table',action='store_true')
    args.add_argument('--point',type=int)
    opt=args.parse_args()
    if opt.verify_prime_table:verify_representatives()
    own=assign()
    low=(F(B-A-BOUND,101)-F(24334*(A+B),10**6*101*38**3))*100/3823
    pi=ceil(low)
    print('large factor primes, one-test ordinary targets, at-most-five-test all targets',pi,100*pi,260*pi)
    if opt.point is not None:
        n=opt.point
        assert n%2==0 and A<n<=B
        s=n%W;r=n%101
        if not r:return
        opts=[('five-test',t) for t in own[s]]
        if gcd(s,W)==1:opts.append(('ordinary single test',(-s)%W))
        for mode,t in opts:
            d=representative(s,t,r)
            assert 101<d<=BOUND or gcd(d,Q)==1
            assert (n-d)%101==0
            print(mode,n,'=',d,'+ 101 *', (n-d)//101)

if __name__=='__main__':main()
