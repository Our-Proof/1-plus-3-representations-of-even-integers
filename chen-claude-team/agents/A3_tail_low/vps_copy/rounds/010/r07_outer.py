"""Cover the empty old mask by the first five true outer nondivisors."""
from itertools import combinations
from math import prod
from r07_margin import Q,O,MARGIN,bounds,costs
E=(97,101,103,107,109,113,127,131,137,139,149,151)

def certify(d):
    end=O+d
    assert 210*prod(E[:8])>end
    rows=[]
    considered=0
    for ix in combinations(range(len(E)),5):
        good=tuple(E[i] for i in ix)
        bad=tuple(E[i] for i in range(ix[-1]) if i not in ix)
        div=210*prod(bad)
        first=(O//div+1)*div
        if first>end:continue
        considered+=1
        nmax=end//div*div
        if (nmax-first)//div+1<30:
            # All five explicitly named moduli and all old moduli must be nondivisors.
            hits=[n for n in range(first,nmax+1,div) if all(n%p for p in (*Q,*good))]
            if not hits:continue
            nmax=max(hits)
        # Rounding the offset upward to a ten-billion grid supports memoized kernels.
        maxdelta=min(d,((nmax-O+10**10-1)//10**10)*10**10)
        upper=[]
        for k in (0,3,4,5):
            bills=bounds(costs(maxdelta,tuple(Q)+good[:k]))
            upper.append((max(x[1] for x in bills),k,bills))
        cost,k,bills=min(upper)
        margin=MARGIN-cost
        assert margin>0,(d,good,bad,margin)
        rows.append((margin,nmax,good,bad,k,bills))
    weakest=min(rows)
    print('outer classes considered and retained, weakest',considered,len(rows),weakest,flush=True)
    return weakest
if __name__=='__main__':
    import sys
    certify(int(sys.argv[1])//210*210)
