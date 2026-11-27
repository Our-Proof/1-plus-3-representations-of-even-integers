"""Replay selected-star and certain-invalid-boundary refunds in any exact mask."""
from pathlib import Path
from itertools import combinations
import json,sys
R=Path(__file__).resolve().parent
p=json.loads((R/'r08-layer30.json').read_text());Q=p['qs'];G=int(p['gross']);S=list(map(int,p['single']));P=[list(map(int,r)) for r in p['pair']]
assert G-sum(S)+sum(map(sum,P))==int(p['empty'])
star=json.loads((R/'r08-star-refund40.json').read_text())
boundary=json.loads((R/'r08-boundary-moments40.json').read_text())
assert Q==star['qs']==boundary['qs'] and G==int(star['gross'])==int(boundary['raw'])
assert int(boundary['bad'])==sum(int(g) for lo,hi,n,g,U in boundary['groups'])
L={}
for name in ['r08-smallz-lower.json','r08-lower30.json','r08-lower30-sol-pairs.json','r08-lower30-sol-pairs2.json','r08-lower30-sol-6630.json','r08-lower30-sol-7410.json']:
    for k,v in json.loads((R/name).read_text()).items():
        L[frozenset(int(q) for q in k.split(',') if q)]=int(v if isinstance(v,str) else dict(v)[40000])

def cap(F):
    F=set(F);I=[i for i,q in enumerate(Q) if q not in F]
    old=G-sum(S[i] for i in I)+sum(P[j][i] for i,j in combinations(I,2))
    D=sum(int(v) for a,b,c,v in star['selected'] if not F.intersection((a,b,c)))
    B=sum(max(0,int(g)-sum(int(U[i]) for i in I)) for lo,hi,n,g,U in boundary['groups'])
    upper=(old-D-B+999999)//1000000+21_416_854_202
    l=max(v for key,v in L.items() if key<=F)
    return l,old,D,B,upper,l-upper
if __name__=='__main__':
    for key in sys.argv[1:] or ['19,23','13,37','13,41','13,43']:
        F=[int(q) for q in key.split(',') if q]
        print(key or 'empty',*cap(F))
