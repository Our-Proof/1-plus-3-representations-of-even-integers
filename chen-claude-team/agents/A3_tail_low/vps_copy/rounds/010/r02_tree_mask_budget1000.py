"""Exact fixed-tree effective gains and uniform true two-moment tolerance, p<=1000 deleted."""
from fractions import Fraction as F
from math import prod,isqrt
from pathlib import Path
from csv import DictReader
import json
HERE=Path(__file__).resolve().parent
m=json.loads((HERE/'r02_tree_mask_meta1000.json').read_text());assert m['scale']==10**6 and m['max_bits']==5 and m['cutoff']==1000
Lref=4823410944433939;M=10002439021859074;R=20000
factor=F('42.84')/F('41.734214');base=F(int(m['root']),m['scale'])*factor
G={int(r['p']):int(r['gain_numerator']) for r in DictReader((HERE/'r02_tree_mask_singles1000.tsv').open(),delimiter='\t')}
pairs={}
for r in DictReader((HERE/'r02_tree_mask_pairs1000.tsv').open(),delimiter='\t'):
    p,q=int(r['p']),int(r['q']);neg,pos=int(r['negative_mass']),int(r['positive_mass']);assert p<q and min(neg,pos)>=0
    pairs[p,q]=max(0,5*neg-2*pos)
assert len(G)==162 and len(pairs)==162*161//2
ratio=[];surplus=[]
for p,g in G.items():
    v=sorted((pairs[tuple(sorted((p,q)))] for q in G if q!=p),reverse=True)
    penalty=-(-sum(v[:10])//10)
    gain=F(g-penalty,m['scale'])*factor
    assert gain>=F(3,2)*Lref/(p-2)
    ratio.append((gain*(p-2)/Lref,p));surplus.append((gain-F(M,3*(p-1)),p))
    print('p, refund floor, ideal fraction floor ppm',p,gain.numerator//gain.denominator,(gain*(p-2)*10**6/Lref).numerator//(gain*(p-2)*10**6/Lref).denominator)
ms,p=min(surplus);assert ms>0
print('min effective ratio',float(min(ratio)[0]),min(ratio)[1],'min small surplus floor',ms.numerator//ms.denominator,p)
P=[p for p in range(17,5001) if all(p%d for d in range(2,isqrt(p)+1))];x=[F(1,p-1) for p in P]
H=sum(x);E=(H*H-sum(v*v for v in x))/2;t=(2*E-H)/3;void=1-2*H/3+E/3
Tmax=sum(x[:11]);assert 2*prod(P[:12])>401*10**16
assert 2*1009**7>401*10**16 and 2*17*1009**6>401*10**16
z=F('.09');assert (2-H)/3+(z+F(1,16))/6<F(1,3)
for T in (z,Tmax):assert t/T+1-H+T/2+F(1,32)<F(1,3)
# Case A: some actually removed prime <=1000. At least one small surplus, at most five unknown >1000.
margin_small=base-R-M*(void+F(5,3*1008))+ms
assert margin_small>0
err_small=margin_small/(M*(H+E))
# Case B: no small removed prime. Keep original artificial-selection high-weight bound Lref,
# and use P2 directly, since sum of deleted big rates <=6/1008.
T=F(6,1008);V=T/1008
margin_big=Lref-R-M*(void+(2-H)*T/3+(T*T+V)/6)
assert margin_big>0
err_big=margin_big/(M*((2*H+E)/3))
print('base count floor',base.numerator//base.denominator)
print('small case margin floor',margin_small.numerator//margin_small.denominator,'relative tolerance ppm',(err_small*10**6).numerator//(err_small*10**6).denominator)
print('big-only case margin floor',margin_big.numerator//margin_big.denominator,'relative tolerance ppm',(err_big*10**6).numerator//(err_big*10**6).denominator)
print('uniform relative tolerance ppm',(min(err_small,err_big)*10**6).numerator//(min(err_small,err_big)*10**6).denominator)
