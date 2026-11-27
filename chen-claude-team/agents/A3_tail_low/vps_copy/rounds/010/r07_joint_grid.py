"""Couple true positive Fourier edges via every incident prime; signed centre terms retained."""
from r07_joint_wide import *
from itertools import combinations
from functools import cache
from time import perf_counter
from collections import defaultdict
PREPAID=((2,36),(5001,5075),(100001,102500),(1000001,1010000),(23000000,23999999),(30900000,30999999),(250000000,400000000))
def unpaid(h):return all(not a<=h<=b for a,b in PREPAID)
LEAVES=tuple(a for a in range(1181,5001) if all(a%r for r in range(2,isqrt(a)+1)))
S=sum(v/d for d,v in L.items())
@cache
def leaf_mass(p):return sum(v/d for d,v in L.items() if d%p==0)
@cache
def b_bounds(p):
    if p>20000//17:
        v=-2*L[p]/p*(S-L[p]/p)-L[p]**2/p
        return v,v
    a,b=quadratic(1);c,d=quadratic(p)
    return F(c-b,T*T), F(d-a,T*T)
@cache
def e_gamma(p,a):
    assert a>20000//17 and a!=p
    return 2*L[a]/a*leaf_mass(p)
@cache
def reciprocal(a):return F(-(-10**14//a),10**14)
def sym2(values):
    z=[reciprocal(a) for a in values]
    return (sum(z)**2-sum(t*t for t in z))/2
# For reuse across q values, do not build every triple cell explicitly.
@cache
def allpairs(p,leaves):
    if len(leaves)<2:return 0
    return simultaneous(F(B,p)*sym2(leaves),len(leaves)*(len(leaves)-1)//2,p,min(leaves))
@cache
def fan(p,q,leaves):
    if not leaves:return 0
    # p=239 or q=239; all remaining primes exceed 1180.
    return simultaneous(F(B,p*q)*sum(reciprocal(a) for a in leaves),len(leaves),min(p,q),min(leaves))

def grid(centres, minleaf=None):
    assert len(centres)==len(set(centres)) and all(p>=17 and all(p%r for r in range(2,isqrt(p)+1)) and unpaid(p) for p in centres)
    g={}
    minleaf=minleaf or {}
    for p in centres:
        for a in LEAVES:
            if a==p or a<minleaf.get(p,1181) or not unpaid(p*a):continue
            k=tuple(sorted((p,a)))
            v=e_gamma(p,a)
            assert v>0 and (k not in g or g[k]==v)
            g[k]=v
    H=defaultdict(F);nbr=defaultdict(set)
    for (p,a),v in g.items():
        H[p]+=v;H[a]+=v;nbr[p].add(a);nbr[a].add(p)
    bp={};const=0
    for p in centres:
        lo,hi=b_bounds(p)
        assert lo>0
        H[p]+=lo
        bp[p]=hi*p*M/(p-1)
        const+=bp[p]
    # Distinct-intersection groups at each center and all other vertices.
    C={}
    for p in centres:
        ns=nbr[p];low=sorted(a for a in ns if a<=1180);high=tuple(sorted(ns-set(low)))
        assert len(low)<=1
        C[p]=allpairs(p,high)
        if low:C[p]+=fan(p,low[0],high)
    # For all noncenter leaves, combine their common collision costs in weighted form.
    # Exact per-leaf caps are used for the small number of centre pairs.
    for p in sorted(nbr.keys()-set(centres)):
        ns=tuple(sorted(nbr[p]))
        C[p]=sum(cap(a*b*p) for a,b in combinations(ns,2))
    edges=[];orig=const
    for (p,a),v in g.items():
        u=cap(p*a)
        base=v*M*(1-F(1,(p-1)*(a-1)))
        folded=v*M*max(F(p,p-1),F(a,a-1))
        solo=base+v*(p*a-p-a)*u
        orig+=max(solo,folded)
        edges.append((p,a,v,u,base,folded))
    return H,C,edges,const,orig

def charge(H,C,edges,const,ks):
    A={p:F(2,ks.get(p,1)+1) for p in H}
    D={p:A[p]/ks.get(p,1) for p in H}
    error=sum(p*H[p]*D[p]*C[p] for p in H)
    v=const+error
    for p,a,g,u,base,folded in edges:
        v+=max(base+max(0,p*a*g-p*H[p]*A[p]-a*H[a]*A[a])*u,folded)
    return ceil(v),ceil(error)

if __name__=='__main__':
    import sys
    spec=[s.split(":") for s in sys.argv[1:]] or [["239"],["4999"]]
    cs=tuple(int(s[0]) for s in spec)
    cuts={int(s[0]):int(s[1]) for s in spec if len(s)>1}
    H,C,edges,const,orig=grid(cs,cuts)
    print("leaf lower limits",cuts,flush=True)
    print('centres',cs,'edges',len(edges),'solo',ceil(orig),'centre and collision sum',[(p,ceil(b_bounds(p)[1]*p*M/(p-1)),C[p]) for p in cs],flush=True)
    paid,error=charge(H,C,edges,const,{})
    print("joint, error, remainder",paid,error,25028276701242-5030761261740-paid,flush=True)
    moduli=sorted([p*a for p,a,*_ in edges]+list(cs))
    assert len(moduli)==len(set(moduli)) and all(unpaid(h) for h in moduli)
    print("moduli, min, max, all distinct",len(moduli),min(moduli),max(moduli),flush=True)
