"""Lower bounds for caps based solely on one, two or three local moments.

The constructed probability laws are used only as moment-matching tests for
pointwise Boolean majorants.  They are not hypotheses about prime distribution.
"""
from fractions import Fraction as F
from itertools import combinations
from math import prod
from pathlib import Path
import json,sys
root=Path(__file__).parent
def floor_data(Q,active):
    h=[F(1,q-1) for q in Q if q not in active]
    s=sum(h);pairs=sum(a*b for a,b in combinations(h,2))
    assert s<1
    upper2=1-s+pairs
    assert all(x*(1-(s-x))>=0 for x in h)
    # The high-intensity component has pair moments scaled by 1/alpha and
    # triple moments exactly equal to the required moments. Residual atoms
    # occur at the empty set, at singletons, or at unordered pairs.
    alpha=1/max(h);t=1/alpha**3
    residual_single=[x*(1-1/alpha**2)-(1-1/alpha)*x*(s-x) for x in h]
    assert min(residual_single)>=0
    residual_zero=1-t-sum(residual_single)-(1-1/alpha)*pairs
    assert residual_zero>=0
    upper3=residual_zero+t*prod(1-alpha*x for x in h)
    allorders=prod(1-x for x in h)
    return upper2,upper3,allorders

def higher_floor(Q,active,m):
    h=[F(1,q-1) for q in Q if q not in active]
    assert sum(h)<1 and m>=1
    e=[F(1)]+[F(0)]*m
    for a in h:
        for j in range(m,0,-1):e[j]+=a*e[j-1]
    if m%2==0:
        return sum((-1)**j*e[j] for j in range(m+1))
    alpha=1/max(h)
    return prod(1-alpha*a for a in h)/alpha**m+sum(
        (-1)**j*(1-F(1,alpha**(m-j)))*e[j] for j in range(m))
def main():
    layer=json.loads((root/'r08-layer30.json').read_text())
    Q=layer['qs'];G=F(int(layer['gross']),10**6)
    lower=json.loads((root/'r08-smallz-lower.json').read_text())
    four=20495130985
    for F0 in [(),(11,),(13,),(17,),(19,),(23,)]:
        key=','.join(map(str,F0))
        if key not in lower:continue
        L=int(dict(lower[key])[40000])
        h2,h3,allorders=floor_data(Q,F0)
        K=[i for i,q in enumerate(Q) if q not in F0]
        true=int(layer['gross'])-sum(int(layer['single'][i]) for i in K)+sum(int(layer['pair'][j][i]) for i,j in combinations(K,2))
        actual=(true+999999)//1000000+four
        print(key or 'empty','lower',L,'actual gap',actual-L,'ideal minus lower by degree 2 / 3 / all',
              *[(G*u).__ceil__()+four-L for u in (h2,h3,allorders)])
    squares=sum(F(1,q-1)**2 for q in Q)+F(1,88)
    print('extended quadratic Bonferroni floor all future primes', (G*(1-squares)/2).__ceil__())
if __name__=='__main__':main()
