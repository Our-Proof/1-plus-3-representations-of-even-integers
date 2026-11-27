"""Construct and verify the complete 2,3-smooth bridge with common prime anchors."""
import argparse
from collections import defaultdict
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '009'))
from r07_reuse import jacobi, probable_filter
from r07_mixed_reuse import prime_factors

H = 4 * 10**18
UPPER = 1 << 433
DEST = HERE / 'lead_smooth23.tsv'


def targets():
    result = {}
    b, three = 0, 1
    while 2*three < UPPER:
        for a in range(max(1, (H//three).bit_length()), ((UPPER-1)//three).bit_length()):
            result[a,b] = three << a
        b, three = b+1, three*3
    return result


def groups(required):
    panels = defaultdict(dict)
    for key, n in required.items():
        panels[(n.bit_length()-1)//16][key] = n
    result = defaultdict(dict)
    for panel in panels.values():
        lower = isqrt(max(panel.values()))+2
        two = (lower-1).bit_length()
        dividers = []
        for i in list(range(two,0,-8))+[0]:
            j, unit = 0, 1 << i
            while unit < lower:
                j, unit = j+1, unit*3
            dividers.append((i,j))
        # Pure prime powers share a single order test and one anchor bank.
        dividers.sort(key=lambda v: all(v))
        for (a,b), n in panel.items():
            for i,j in dividers:
                if a>=i and b>=j:
                    result[i,j][a,b] = n
                    break
            else:
                raise ValueError(('no common factor',a,b))
    return result


def trace(t,k,n):
    left,right = 2,t
    for bit in bin(k)[2:]:
        between=(left*right-t)%n
        if bit=='0':
            left,right=(left*left-2)%n,between
        else:
            left,right=between,(right*right-2)%n
    return left


def plus(n,rad,w):
    root=pow(w,(n-1)//rad,n)
    if rad==2:return root==n-1
    if rad==3:return (root*root+root+1)%n==0
    if rad==6:return (root*root-root+1)%n==0
    raise ValueError(rad)


@lru_cache(maxsize=32768)
def minus(n,rad,t):
    return gcd(t*t-4,n)==1 and trace(t,(n+1)//rad,n)=={2:-2,3:-1,6:1}[rad]%n


def generate(required):
    probable=probable_filter()
    small=prime_factors(251)
    rows=[]
    for (i,j), pending in sorted(groups(required).items(),key=lambda e:max(e[1].values())):
        unit=2**i*3**j
        rad=(2 if i else 1)*(3 if j else 1)
        assert (unit-1)**2>max(pending.values())
        bound=min(2**19,(min(pending.values())-3)//unit)
        allowed=bytearray([1])*(bound+1)
        for ell in small:
            if unit%ell:
                pos=pow(unit,-1,ell)
                allowed[pos::ell]=bytes((bound-pos)//ell+1)
        for d in range(1,bound+1):
            if not pending:break
            if not allowed[d]:continue
            q=d*unit-1
            if not probable(q):continue
            t=None
            for key,n in list(pending.items()):
                p=n-q
                if not probable(p):continue
                if t is None:
                    t=next((s for s in range(3,160) if jacobi(s*s-4,q)==-1 and minus(q,rad,s)),0)
                    if not t:break
                w=next((s for s in range(2,160) if plus(p,rad,s)),0)
                if not w:continue
                rows.append((*key,i,j,d,w,t))
                del pending[key]
        if pending:raise ValueError(('anchor range exhausted',i,j,len(pending)))
        print('divisor exponents and cumulative count',i,j,len(rows),flush=True)
    return sorted(rows)


def verify(rows,required):
    seen=set()
    for a,b,i,j,d,w,t in rows:
        if (a,b) not in required or (a,b) in seen or not (0<=i<=a and 0<=j<=b and i+j>0 and d>0):
            raise ValueError(('invalid row',a,b))
        n=required[a,b]
        unit=2**i*3**j
        rad=(2 if i else 1)*(3 if j else 1)
        q=d*unit-1
        p=n-q
        if min(p,q)<=2 or (unit-1)**2<=n or not plus(p,rad,w) or not minus(q,rad,t):
            raise ValueError(('invalid prime-pair certificate',a,b))
        seen.add((a,b))
    if seen!=required.keys():raise ValueError('incomplete set of targets')
    print('verified pairs, smallest/largest',len(rows),min(required.values()),max(required.values()),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate',action='store_true')
    parser.add_argument('--plan',action='store_true')
    args=parser.parse_args()
    required=targets()
    if args.plan:
        print(len(required),len(groups(required)))
    elif args.generate:
        rows=generate(required)
        verify(rows,required)
        scratch=DEST.with_suffix('.tmp')
        scratch.write_text(''.join(' '.join(map(str,row))+'\n' for row in rows))
        scratch.replace(DEST)
    else:
        verify([tuple(map(int,l.split())) for l in DEST.read_text().splitlines()],required)
