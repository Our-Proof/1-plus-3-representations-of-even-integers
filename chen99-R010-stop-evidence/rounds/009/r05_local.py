"""Check short prime-anchor bridges, an actual failed-offset chain, and Lucas roots."""
from functools import cache
from itertools import combinations
from math import gcd, prod
from pathlib import Path
import json

TRIPLE=4005000000000088547
LOW=4005000000000016609
QUAD=4005000000000219379
N=QUAD+2007
BAD=(1625,3159,4815,6399,8103,9819,11493)
SHORT_BAD=(1185,2415,3689,4895,6015,7257,8379,9483,10773)
ROOTS=([TRIPLE-k for k in (0,4,78,1444)]+[QUAD-k for k in (0,2,6,8,92)]+
       [LOW-k for k in (0,212,1856)]+[N-d for d in BAD+SHORT_BAD])


def multiplicities(n):
    omega=bytearray(n+1)
    for p in range(2,n+1):
        if omega[p]:continue
        power=p
        while power<=n:
            for j in range(power,n+1,power):omega[j]+=1
            power*=p
    return omega


def check_graph():
    nodes=json.loads(Path(__file__).with_name('r05_local_lucas.json').read_text())
    @cache
    def prime(n):
        if n==2:return True
        a,fs=nodes[str(n)]
        assert 1<a<n and prod(fs)==n-1 and all(2<=q<n and prime(q) for q in fs)
        assert pow(a,n-1,n)==1
        assert all(gcd(pow(a,(n-1)//q,n)-1,n)==1 for q in set(fs))
        return True
    assert all(prime(n) for n in ROOTS)
    assert prime.cache_info().currsize==len(nodes)+1
    return len(nodes)+1


def check_bridges():
    om=multiplicities(14000)
    def good(t):return 1<=om[t]<=2
    def leftovers(width,ds):
        return [t for t in range(3,width+2,2) if all(not good(t+d) for d in ds)]
    for n,holes in [(738,[927]),(862,[927,1515,1521,1547])]:
        assert leftovers(2*n,(0,4,78))==holes
        assert all(good(t+1444) for t in holes)
        print('triple slot count, missing offsets',n,holes)
    assert leftovers(2004,(0,2,6,8))==[]
    assert leftovers(1306,(0,212,1856))==[]
    assert all(not good(1309+k) for k in (0,212,1856))
    assert all(not good(2007+k) for k in (0,2,6,8))
    assert leftovers(3720,(0,2,6,8,92))==[]
    assert all(not good(3723+k) for k in (0,2,6,8,92))
    assert gcd(N,30030)==2
    assert all(om[d]>=3 for d in BAD)
    assert max(b-a for a,b in zip((1,)+BAD,BAD+(12003,)))<=1724
    assert all(om[d]>=3 for d in SHORT_BAD)
    assert max(b-a for a,b in zip((1,)+SHORT_BAD,SHORT_BAD+(12003,)))<=1306
    # A single good true prime also exists for this N.
    assert N-(QUAD-92)==2099 and om[2099]==1
    print('quad/five-anchor fully covered prefixes',1002,1860)
    for n in (738,862):
        mask=(1<<n)-1;bits=sum(1<<j for j in range(n+1724) if good(3+2*j))
        miss=[mask&~(bits>>j) for j in range(1725)]
        least=n;tested=0;max_prefix=-1;extremal=[]
        for a,b in combinations(range(1,1725),2):
            if len({0,a%3,b%3})==3: continue
            tested+=1
            faults=miss[0]&miss[a]&miss[b]
            least=min(least,faults.bit_count())
            prefix=(faults&-faults).bit_length()-1 if faults else n
            if prefix==max_prefix:extremal.append((2*a,2*b))
            if prefix>max_prefix:max_prefix,extremal=prefix,[(2*a,2*b)]
        assert tested==1154601
        assert least==({738:1,862:4}[n])
        assert max_prefix==653 and extremal==[(212,1856)]
        print('slot count, admissible triples tried, minimum holes',n,tested,least)
    print('unique longest prefix over anchored prime triples',max_prefix,extremal)
    print('real bad-prime chain (offsets), actual upper gap',BAD,max(y-x for x,y in zip(BAD,BAD[1:])))


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--point',type=int,help='find an explicit representation using the supplied prime roots and a remainder up to 14000')
    args=parser.parse_args()
    print('Lucas nodes including 2',check_graph())
    if args.point is None:
        check_bridges()
    else:
        assert args.point>=4 and args.point%2==0
        om=multiplicities(14000)
        for p in sorted(set(ROOTS),reverse=True):
            d=args.point-p
            if 2<=d<len(om) and 1<=om[d]<=2:
                print(args.point,'=',p,'+',d,'; Omega(remainder) =',om[d])
                break
        else:
            print('No representation from the supplied roots with remainder at most 14000.')
