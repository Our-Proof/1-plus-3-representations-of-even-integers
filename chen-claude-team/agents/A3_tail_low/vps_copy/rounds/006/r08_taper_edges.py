"""Nonnegative transformed endpoint masses for the tapered-log majorant."""
from bisect import bisect_right
from fractions import Fraction
import json
from r08_23 import A,B,Z
from r08_weight import prime_list, upper_weight, guaranteed_small
from r08_p2_fine import dusart_upper
from r08_auxcheck import pair_table

def taper_edges():
    ps=prime_list(3_000_000)
    # The established pair table used the Dusart bound above 2*10^6.
    edge=sorted(pair_table(ps,B,Z))
    cube=edge[-1]
    rank={t:i for i,t in enumerate(edge)}
    product_lower=[];remaining=[];upper=[];mass=[]
    prev=bisect_right(ps,Z)
    u=v=1
    while Z**3*u<B*v:
        product_lower.append(Z**2*u//v)
        remaining.append(min(cube,(B*v-1)//(Z**2*u)))
        u*=257
        v*=256
        t=min((Z*u-1)//v,(B-1)//Z**2)
        upper.append(min(cube,t))
        end=max(prev,dusart_upper(t,ps))
        mass.append(end-prev)
        prev=end
    bins=1024
    den=Fraction(4284,100)
    cap=upper_weight((32*(B-2)+33)//34,den)
    width=[min(cap,upper_weight(B-j*B//bins,den)) for j in range(bins)]+[0]
    out=[0]*len(edge)
    for s,c in enumerate(product_lower):
        last=rank[remaining[s]]
        count=[0]*(last+1)
        for j in range(s//2+1):
            k=s-j
            pairs=mass[j]*mass[k] if j!=k else mass[j]*(mass[j]+1)//2
            count[rank[min(upper[j],remaining[s])]]+=pairs
        tail=0
        nxt=0
        for j in range(last,-1,-1):
            a0=Z+1 if j==0 else edge[j-1]+1
            w=width[min(bins,a0*c*bins//B)]
            assert w>=nxt
            out[j]+=count[j]*w+tail*(w-nxt)
            tail+=count[j]
            nxt=w
    return [[t,str(w)] for t,w in zip(edge,out)]

def correction():
    ps=prime_list(3_000_000)
    aux=[p for p in ps if 7<p<=89]
    small=guaranteed_small(ps,aux,32,extended=True)
    cap=upper_weight((32*(B-2)+33)//34,Fraction(4284,100))
    return sum((min(cap,(j+1)*10**6//16)-j*10**6//16)*value
               for j,value in enumerate(small,1))//10**6

if __name__=='__main__':
    import sys
    if '--correction' in sys.argv: print(correction())
    else: print(json.dumps(taper_edges(),separators=(',',':')))
