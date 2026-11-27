"""Exact b-interval histograms and an upper count of the associated (a,c)."""
from bisect import bisect_left,bisect_right
from functools import lru_cache
from itertools import combinations
from math import isqrt
from r08_23 import A,B,Z
from r08_p2_fine import dusart_upper,prime_list

def middle(z=Z,division=10):
    largest=isqrt((B-1)//z)
    ps=prime_list(largest+10)
    # a<=cubrt(B) and b<=sqrt(B/z); all relevant lower endpoints exact.
    @lru_cache(None)
    def pi(t):
        if t<=ps[-1]: return bisect_right(ps,t)
        return dusart_upper(t,ps)
    a_edges=[z]
    while a_edges[-1]**3<B:
        a_edges.append(257*a_edges[-1]//256)
    aux=[p for p in ps if 7<p<=89]
    qs=[(p,q) for p,q in combinations(aux,2)]
    b_edges=[z]
    while b_edges[-1]<largest:
        b_edges.append(min(largest,b_edges[-1]+max(1,b_edges[-1]//division)))
    answer=0
    rows=[]
    for u,v in zip(b_edges,b_edges[1:]):
        bins=ps[pi(u):pi(v)]
        # c>=b>u, a<=b<=v, and ac<B/u.
        pairs=0
        for lo,hi in zip(a_edges,a_edges[1:]):
            if lo>=v: break
            count=pi(min(hi,v))-pi(lo)
            max_c=(B-1)//((lo+1)*(u+1))
            if max_c<=u: break
            pairs+=count*(pi(max_c)-pi(u))
        def profile(d,lower):
            hist=[0]*d
            for b in bins: hist[b%d]+=1
            return min(hist[1:]) if lower else max(hist)
        single={q:profile(q,True) for q in aux}
        joint={(p,q):profile(p*q,False) for p,q in qs}
        used=[]
        saving=0
        for q in sorted(aux,key=single.get,reverse=True):
            gain=single[q]-sum(joint[min(q,r),max(q,r)] for r in used)
            if gain>0: used.append(q);saving+=gain
        bound=pairs*(len(bins)-saving)
        rows.append([u,v,bound])
        answer+=bound
    return answer,rows
if __name__=='__main__':
    import sys,json
    result=middle(*(int(s) for s in sys.argv[1:]))
    print(json.dumps(result))
