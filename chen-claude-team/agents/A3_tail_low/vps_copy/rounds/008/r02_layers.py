"""Layer reciprocal witness masses and allow the Chebotarev endpoints to depend on the rough number."""
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import ceil,prod
from pathlib import Path
import json
import sys

from r02_weighted_average import A,B,CUT,Q,SIEVE_LIMIT,ceil_root,log_milli,prime_list,upper_bad_prefixes

norm=Fraction(1071,25)


def exact_tree(n,items,cell):
    full=(1<<n)-1
    @cache
    def tree(yes,no):
        if not any((d&yes)==yes and not(d&no) for d in items):return 0
        best=cell(yes,no)
        free=full^(yes|no)
        while free:
            bit=free&-free;free-=bit
            best=min(best,tree(yes|bit,no)+tree(yes,no|bit))
        return best
    return tree(0,0)


def prime_caps(h,x):
    sq=ceil_root(x,2); lx=Fraction(log_milli(x,True),1000)
    pi=Fraction(314159,100000)
    constant=2*sq/norm*(lx**2/(8*pi)+2)
    slope=2*sq/norm*(lx/(2*pi)+2)
    @cache
    def err(d):
        return ceil(constant+slope*Fraction(log_milli(d,True),1000))
    @cache
    def chosen(mask):
        return tuple(q for i,q in enumerate(Q) if mask&(1<<i))
    @cache
    def bound(yes,no):
        base=prod(chosen(yes));missing=chosen(no)
        modulus=base*prod(missing)
        phi=prod(q-1 for q in chosen(yes|no))
        num=prod(q-2 for q in missing)
        density=Fraction(num,phi)
        # For 3 not dividing the target, only the other unit class can contribute.
        if 3 in missing:
            base*=3
            missing=tuple(q for q in missing if q!=3)
        errors=sum(err(base*prod(c)) for r in range(len(missing)+1) for c in combinations(missing,r))
        cap=ceil(h*density/norm)+errors
        # There are exactly num permitted prime unit classes modulo modulus.
        loggap=Fraction(log_milli(h,False)-log_milli(modulus,True),1000)
        assert loggap>0
        bt=ceil(2*h*density*lx/(norm*loggap))
        best=min(cap,bt)
        fixed=yes|no
        while fixed:
            bit=fixed&-fixed;fixed-=bit
            best=min(best,bound(yes&~bit,no&~bit))
        return best
    return bound


def guarantee(h,edges,masses,lower):
    possible=sorted((d for d in lower if d&15!=15),key=lower.get)
    cells=[prime_caps(h,max(CUT+h,B-e)) for e in [0]+edges[:-1]]
    # Quotient positive sums by the positive lower mass on every failed even N.
    failures=Fraction(0)
    for j,d in enumerate(possible):
        items=possible[:j+1]
        weights=[exact_tree(len(Q),items,c) for c in cells]
        assert all(p>=q for p,q in zip(weights,weights[1:]))
        cost=sum(t*(p-q) for t,p,q in zip(masses,weights,weights[1:]+[0]))
        step=Fraction(1,lower[d])
        if j+1<len(possible):step-=Fraction(1,lower[possible[j+1]])
        failures+=step*cost
    return max(0,h//2-int(failures))


def toy():
    # Every subset of eight masks of a three-prime wheel. Cell majorants are
    # direct per-m maxima over actual CRT unit shifts, with no AP theorem.
    qs=(3,5,7); full=7
    items=(11,13,17,19,23,29,31,37)
    def prime(n):
        return n>=2 and all(n%i for i in range(2,int(n**.5)+1))
    def mask(n):
        return sum(1<<i for i,p in enumerate(qs) if n%p==0)
    all_ns=list(range(102,402,2))
    exact={d:0 for d in range(8)}
    local={m:{d:0 for d in range(8)} for m in items}
    for n in all_ns:
        for m in items:
            if prime(n-m):
                local[m][mask(n)]+=1;exact[mask(n)]+=1
    @cache
    def cell(yes,no):
        return len(items)*max(sum(v for d,v in hist.items() if d&yes==yes and not d&no) for hist in local.values())
    for subset in range(256):
        eligible=[d for d in range(8) if subset&(1<<d)]
        assert exact_tree(3,eligible,cell)>=sum(exact[d] for d in eligible)
    lower={d:d%3+1 for d in range(8)}
    flags=sum(sum(prime(n-m) for m in items)>=lower[mask(n)] for n in all_ns)
    ds=sorted(lower,key=lower.get)
    layers=Fraction(0)
    for j,d in enumerate(ds):
        w=Fraction(1,lower[d])-(Fraction(1,lower[ds[j+1]]) if j+1<len(ds) else 0)
        layers+=w*exact_tree(3,ds[:j+1],cell)
    assert flags<=int(layers)
    return flags,int(layers)

if __name__=='__main__':
    print('3-prime wheel: all 256 subsets pass; actual threshold crossings, bound:',*toy(),flush=True)
    ps=prime_list(SIEVE_LIMIT)
    count=int(sys.argv[1]) if len(sys.argv)>1 else 32
    edges,masses=upper_bad_prefixes(count,ps)
    raw=json.loads(Path(__file__).with_name('r05_lower_masks.json').read_text())
    lower={mask:int(raw[str(prod(q for i,q in enumerate(Q) if mask&(1<<i)))]) for mask in range(32)}
    for h in ([int(t) for t in sys.argv[2:]] or [B-A,10**12,5*10**11,3*10**11,2*10**11,10**11,10**10,10**9,10**8]):
        print('bin count, subwindow width, guaranteed P2:',count,h,guarantee(h,edges,masses,lower),flush=True)
