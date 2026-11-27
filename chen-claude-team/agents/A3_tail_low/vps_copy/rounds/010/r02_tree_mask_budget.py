"""Uniform ideal-mask budget from a fixed signed sieve tree with deleted artificial hits."""
from fractions import Fraction as F
from math import prod,isqrt
from pathlib import Path
from csv import DictReader
import json
HERE=Path(__file__).resolve().parent
m=json.loads((HERE/'r02_tree_mask_meta.json').read_text());scale=m['scale'];assert scale==10**6 and m['max_bits']<=5
Lref=4823410944433939;M=10002439021859074;R=20000
raw=F(int(m['root']),scale);factor=F('42.84')/F('41.734214');base=raw*factor
G={int(r['p']):int(r['gain_numerator']) for r in DictReader((HERE/'r02_tree_mask_singles.tsv').open(),delimiter='\t')}
pairs={}
for r in DictReader((HERE/'r02_tree_mask_pairs.tsv').open(),delimiter='\t'):
    p,q=int(r['p']),int(r['q']);neg,pos=int(r['negative_mass']),int(r['positive_mass'])
    assert p<q and min(neg,pos)>=0
    pairs[p,q]=max(0,5*neg-2*pos)
assert len(pairs)==len(G)*(len(G)-1)//2
# For any F of <=11 actual removed primes, each r is incident to <=10 pairs.
# Pair penalty is max(negative-.4 positive,0).  Split each equally to endpoints.
ratio=[]
for p,g in G.items():
    v=sorted((pairs[tuple(sorted((p,q)))] for q in G if q!=p),reverse=True)
    penalty=-(-sum(v[:10])//10)
    gain=F(g-penalty,scale)*factor
    assert gain>=F(89,100)*Lref/(p-2)
    ratio.append((gain*(p-2)/Lref,p))
    print('p, weighted effective gain numerator, refund floor, ideal fraction floor',p,g-penalty,gain.numerator//gain.denominator,(gain*(p-2)*10**6/Lref).numerator//(gain*(p-2)*10**6/Lref).denominator)
print('minimum exact effective ideal fraction',float(min(ratio)[0]),'prime',min(ratio)[1])
P=[p for p in range(17,5001) if all(p%d for d in range(2,isqrt(p)+1))];x=[F(1,p-1) for p in P]
H=sum(x);E=(H*H-sum(v*v for v in x))/2;t=(2*E-H)/3;void=1-2*H/3+E/3
Tmax=sum(x[:11]);assert 2*prod(P[:12])>401*10**16 and 311**8*2>401*10**16
# Auxiliary mask F removes hit parameters x.  T=sum_{p in F}x,V=sum_{p in F}x²<=T/16.
# Difference P2<=T/3 for T<=.09; Q<=T/3 for .09<=T<=Tmax by convex endpoints.
a=F('.09');assert (2-H)/3+(a+F(1,16))/6<F(1,3)
for T in (a,Tmax):assert t/T+1-H+T/2+F(1,32)<F(1,3)
assert F(89,100)*Lref>M/3
# All small removed primes are fully paid by their independent effective lower gains.
# Unknown >=311: at most 7 by product, so T_large<=7/310.
margin=base-R-M*(void+F(7,930))
assert margin>0
# Even the more expensive quadratic Q has lower/upper moment perturbation coefficient <=H+E.
err=margin/(M*(H+E))
print('base count floor',base.numerator//base.denominator,'ideal all-mask margin floor',margin.numerator//margin.denominator)
print('symmetric relative actual first/second moment error tolerance floor e6', (err*10**6).numerator//(err*10**6).denominator)
