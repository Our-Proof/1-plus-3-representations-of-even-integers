"""Exact comparison of the chosen grouped policy with every individual subset."""
from fractions import Fraction as F
from itertools import combinations
from math import prod

P=(3,5,7,11,13,17,19)
buckets=((2,(3,)),(3,(5,7)),(4,(11,13,17,19)))
bins={p:(k,n) for n,(k,ps) in enumerate(buckets) for p in ps}
top=16
g=lambda p:F(1,p-1)
V=prod(1-g(p) for p in P)
def toy(root,upper):
    terminal=lambda B:F(2**B,40000)
    H=[[terminal(B) for B in range(top+1)] for _ in range(2)]
    decisions={}
    for k,ps in buckets:
        E=[sum(prod(g(p) for p in s) for s in combinations(ps,j)) for j in range(len(ps)+1)]
        fail=prod(1/(1-g(p)) for p in P if p>=min(ps))
        W=[[F(0)]*(top+1) for _ in range(2)]
        for par in range(2):
            for B in range(top+1):
                extra=F(0)
                for j in range(min(len(ps),(top-B)//k+2),0,-1):
                    bn=B+j*k; pn=par^(j%2)
                    checked=bool(pn)==upper
                    stop=checked and (bn+k>top or fail<=H[pn][bn]+extra)
                    decisions[B,par,k,j]=stop
                    value=fail if stop else H[pn][bn]+extra if bn<=top else 0
                    extra=E[j]*value/E[j-1]
                W[par][B]=H[par][B]+extra
        H=W
    kept=[];failed=[]
    def visit(prefix,B,idx):
        if idx<0:return
        k,ps=buckets[idx]
        visit(prefix,B,idx-1)
        for n in range(1,len(ps)+1):
            if decisions.get((B,len(prefix)%2,k,n),False):
                for sub in combinations(reversed(ps),n):failed.append(prefix+sub)
                break
            for sub in combinations(reversed(ps),n):
                cur=prefix+sub;bn=B+n*k
                assert bn<=top
                kept.append((cur,bn))
                visit(cur,bn,idx-1)
    kept.append(((),root));visit((),root,len(buckets)-1)
    f=sum(prod(map(g,d))*prod(1-g(p) for p in P if p<d[-1]) for d in failed)
    v=sum((-1)**len(d)*prod(map(g,d)) for d,_ in kept)
    assert v-V==f if upper else V-v==f
    exact=f/V+sum(terminal(B)*prod(map(g,d)) for d,B in kept)
    assert exact<=H[0][root]
    for n in range(len(P)+1):
        for s in combinations(P,n):
            val=sum((-1)**len(d) for d,B in kept if set(d)<=set(s))
            assert val>=int(not s) if upper else val<=int(not s)
    return len(kept),len(failed),exact,H[0][root]
if __name__=='__main__':
    for root in (0,4):
        for upper in (False,True):print(root,upper,*toy(root,upper))
