"""Rank monotonicity and partial summation inside the three-factor boxes."""
from bisect import bisect_right
from math import isqrt
from pathlib import Path
import json,sys
from r08_23 import B,Z
from r08_p2_fine import dusart_upper,prime_list

SCALE=10**9
WEIGHT_STEPS=1024

def at_weight(bin_index, fourths):
    if bin_index==0:return SCALE
    a=(WEIGHT_STEPS-bin_index)*B
    b=(B-2)*WEIGHT_STEPS
    left,right=0,SCALE
    while right-left>1:
        mid=(left+right)//2
        if mid**4*b**fourths>=SCALE**4*a**fourths:right=mid
        else:left=mid
    return right

def moments(profile):
    ps=prime_list(2_000_000)
    cube=profile[-1][0]
    assert cube**3<B<=(cube+1)**3
    edge=[Z]+[x for x,n in profile]
    caps=[0]+[n for x,n in profile]
    for j in range(len(caps)-2,0,-1): caps[j]=min(caps[j],caps[j+1])
    for j in range(1,len(caps)):
        caps[j]=min(caps[j],caps[j-1]+bisect_right(ps,edge[j])-bisect_right(ps,edge[j-1]))
    assert all(a<=b for a,b in zip(caps,caps[1:]))
    delta=[b-a for a,b in zip(caps,caps[1:])]
    weights=[tuple(at_weight(k,a) for a in range(1,5)) for k in range(WEIGHT_STEPS+1)]
    rank={x:i for i,x in enumerate(edge)}
    upper=[]
    remaining=[]
    product_lower=[]
    masses=[]
    prev=bisect_right(ps,Z)
    u=v=1
    while Z**3*u<B*v:
        product_lower.append((Z**2*u)//v)
        remaining.append(min(cube,(B*v-1)//(Z*Z*u)))
        u*=257
        v*=256
        end=min((Z*u-1)//v,(B-1)//Z**2)
        upper.append(min(cube,end))
        current=max(prev,dusart_upper(end,ps))
        masses.append(current-prev)
        prev=current
    totals=[0]*4
    unweighted=0
    for s,c0 in enumerate(product_lower):
        # Prefix upper at the preceding smallest-prime endpoint gives the
        # largest allowed weight of any atom in that new slice.
        hist=[[0]*(rank[remaining[s]]+1) for _ in range(4)]
        for j in range(1,len(hist[0])):
            slot=min(WEIGHT_STEPS,(edge[j-1]+1)*c0*WEIGHT_STEPS//B)
            for a,w in enumerate(weights[slot]):
                hist[a][j]=hist[a][j-1]+w*delta[j-1]
        for i in range(s//2+1):
            j=s-i
            ways=masses[i]*masses[j] if i!=j else masses[i]*(masses[i]+1)//2
            e=rank[min(upper[i],remaining[s])]
            unweighted+=ways*caps[e]
            for a in range(4): totals[a]+=ways*hist[a][e]
    # No four-factor product falls below (Z+1)^4.
    fourweights=weights[(Z+1)**4*WEIGHT_STEPS//B]
    return unweighted,[(n+w*21416841962+SCALE-1)//SCALE for n,w in zip(totals,fourweights)]

if __name__=='__main__':
    print(moments(json.load(sys.stdin)))
