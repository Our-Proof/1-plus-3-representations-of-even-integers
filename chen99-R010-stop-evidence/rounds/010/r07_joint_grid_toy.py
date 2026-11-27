"""Independent finite phase test of the graph pointwise inequality, including folded masks."""
from itertools import product
from math import prod
from fractions import Fraction as F
P=(17,19,23,29)
E={(17,19): F(21,113),(17,23):F(17,111),(19,23):F(5,119), (17,29): F(9,109),(19,29):F(13,117)}
b={17:F(71,101),19:F(73,103),23:F(0),29:F(0)}
H={v:b[v]+sum(g for uv,g in E.items() if v in uv) for v in P}
nbr={v:tuple(w for w in P if tuple(sorted((v,w))) in E) for v in P}
from itertools import combinations
count=0
for mask in product((0,1),repeat=len(P)):
    Nmask=dict(zip(P,mask))
    # Each point m has a unit residue at each v, so a hit is impossible if Nmask[v]=0.
    possible=[bits for bits in product((0,1),repeat=len(P)) if all(x<=z for x,z in zip(bits,mask))]
    for ks in ({},{17:2},{17:2,19:3,23:1,29:2}):
        A={v:F(2,ks.get(v,1)+1) for v in P};D={v:A[v]/ks.get(v,1) for v in P}
        for bits in possible:
            I=dict(zip(P,bits));M=1
            actual=sum(g*((u*I[u]-1)*(v*I[v]-1)-F(prod(-1 if Nmask[w] else w-1 for w in (u,v)),(u-1)*(v-1))) for (u,v),g in E.items())
            actual-=sum(b[v]*(v*I[v]-1+F(-1 if Nmask[v] else v-1,v-1)) for v in P)
            C={v:sum(I[v]*I[u]*I[w] for u,w in combinations(nbr[v],2)) for v in P}
            const=sum(v*b[v]*F(1,v-1) for v in P)
            upper=const+sum(v*H[v]*D[v]*C[v] for v in P)
            for (u,v),g in E.items():
                coeff=u*v*g-u*H[u]*A[u]-v*H[v]*A[v]
                folded=g*max(F(u,u-1),F(v,v-1))
                unit=g*(1-F(1,(u-1)*(v-1)))+max(0,coeff)*I[u]*I[v]
                upper+=max(folded,unit)
            assert actual<=upper,(mask,bits,ks,actual,upper)
            count+=1
print('all consistent masks and hit states, tested parameter sets',count)
