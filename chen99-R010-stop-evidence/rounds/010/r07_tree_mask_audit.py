"""Independent rational audit of the 02 fixed-tree aggregate-mask budget."""
from csv import DictReader
from pathlib import Path
from fractions import Fraction as F
from math import isqrt,prod
import json
D=Path(__file__).parent
m=json.loads((D/'r02_tree_mask_meta.json').read_text());assert m['scale']==10**6 and m['max_bits']==5
A=952077;B=47923;assert A+B==10**6
assert int(m['root'])==A*4755408034839529+B*3411963070061945
p=[q for q in range(17,308) if all(q%d for d in range(2,isqrt(q)+1))]
G={int(r['p']):int(r['gain_numerator']) for r in DictReader((D/'r02_tree_mask_singles.tsv').open(),delimiter='\t')}
assert sorted(G)==p
pen={q:[] for q in p};keys=set()
for r in DictReader((D/'r02_tree_mask_pairs.tsv').open(),delimiter='\t'):
    a,b=int(r['p']),int(r['q']);n,u=int(r['negative_mass']),int(r['positive_mass'])
    assert a<b and a in G and b in G and (a,b) not in keys and min(n,u)>=0
    keys.add((a,b));loss=max(F(0),n-F(2,5)*u)
    pen[a].append(loss);pen[b].append(loss)
assert len(keys)==len(p)*(len(p)-1)//2
fac=F(42840000,41734214);L0=F(int(m['root']),10**6)*fac;Lref=4823410944433939
rat=[];effective={}
for q in p:
    # Split each edge charge between its two endpoints: at most 10 selected neighbors.
    lower=(G[q]-sum(sorted(pen[q],reverse=True)[:10])/2)*fac/10**6
    effective[q]=lower
    rat.append((lower*F(q-2,Lref),q))
assert min(rat)[0]>F(89,100)
P=[q for q in range(17,5001) if all(q%d for d in range(2,isqrt(q)+1))]
x=[F(1,q-1) for q in P];H=sum(x);E=(H*H-sum(v*v for v in x))/2
T=sum(x[:11]);assert 2*prod(P[:12])>401*10**16 and 2*311**8>401*10**16
base=1-F(2,3)*H+E/3;t=(2*E-H)/3;M=10002439021859074
# Uniform sharper bound also valid: ratio to MT at most .328475254, as previously derived.
a=F(13,200);u=max((2-H)/3+(a+F(1,16))/6,t/a+1-H+a/2+F(1,32),t/T+1-H+T/2+F(1,32));assert u<F(1,3)
assert F(89,100)*Lref>M/3
margin=L0-20000-M*(base+F(7,930));assert margin>0
eps=margin/(M*(H+E));print('table exact prime count',len(p),'pairs',len(keys),'min ideal effective ratio',float(min(rat)[0]),'at',min(rat)[1])
print('root base floor',L0.numerator//L0.denominator,'uniform extra ideal coefficient',float(u))
print('margin floor conventional M/3',margin.numerator//margin.denominator,'common tolerance',float(eps))
# Sharpen unknown cost using exact 7 smallest available primes >307 and sharper coefficient.
unknown=[q for q in P if q>307][:7];Tbig=sum(F(1,q-1) for q in unknown)
new=L0-20000-M*(base+u*Tbig);print('sharp unknown T bound',float(Tbig),'margin floor',new.numerator//new.denominator,'tolerance',float(new/(M*(H+E))))

# Keep effective small-prime surplus, and separate the wholly large mask.
Vbig=sum(F(1,(q-1)**2) for q in unknown)
assert 2*17*prod(unknown)>401*10**16
T6=sum(F(1,q-1) for q in unknown[:6])
sur=min((g-M*u*F(1,q-1),q) for q,g in effective.items())
assert sur[0]>0
onlybig=F(Lref-20000)-M*(base+((2-H)*Tbig+(Tbig*Tbig+Vbig)/2)/3)
withsmall=L0-20000-M*(base+u*T6)+sur[0]
print('min small effective surplus floor',sur[0].numerator//sur[0].denominator,'p',sur[1])
print('all-large mask margin floor',onlybig.numerator//onlybig.denominator,'common relative tolerance',float(onlybig/(M*(F(2,3)*H+E/3))))
print('mask with a small prime margin floor',withsmall.numerator//withsmall.denominator,'common relative tolerance',float(withsmall/(M*(H+E))))
