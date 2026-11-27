"""Exact finite LP for unknown tail-pair moment even after fixing true prefix and cross moment."""
from fractions import Fraction as F
from math import isqrt
from collections import defaultdict
from pathlib import Path
from ast import literal_eval
from itertools import combinations
HERE=Path(__file__).resolve().parent
lines=(HERE/'r05_k_sample_variance.txt').read_text().splitlines()
def get(key):return literal_eval(next(x[len(key):] for x in lines if x.startswith(key)))
cap=dict(get('prefix-product capacity histogram '));joint=dict(get('prefix 149 with tail joint K histogram '))
m=sum(cap.values());assert m==sum(joint.values())==5481077
T=sum(t*n for (k,t),n in joint.items());cross=sum(k*t*n for (k,t),n in joint.items());A1S=sum(k*n for (k,t),n in joint.items())
A2S=sum(k*(k-1)//2*n for (k,t),n in joint.items());A2T=sum(t*(t-1)//2*n for (k,t),n in joint.items())
assert (A1S+T,A2S+cross+A2T)==(5910135,3135739)
rows=[(k,c-k,n,F(c-k-1,2)) for (k,c),n in cap.items() if c>k]
# For a class with prefix k and allowed tail t in [0,r], C(t,2)<= (r-1)t/2.
# Convexity allows fractional mass at 0,r, so the inequality describes the exact
# maximum of that finite relaxation. y=total tail hits of the class, y in [0,nr].
def greed(lam,order):
    left=T;orig=F(0);cr=0;ys=[]
    for j in sorted(range(len(rows)),key=lambda j:(rows[j][3]-lam*rows[j][0],order*rows[j][0]),reverse=True):
        k,r,n,s=rows[j];take=min(left,n*r);left-=take;orig+=s*take;cr+=k*take;ys.append((j,take))
    assert left==0
    return orig+lam*(cross-cr),cr,orig,dict(ys)
# A dual minimizer for one remaining equality is at a change of greedy slope order.
queries={F(0)}
for a,b in combinations(rows,2):
    if a[0]!=b[0]:queries.add((a[3]-b[3])/(a[0]-b[0]))
best=min((greed(l,1)[0],l) for l in queries)
value,lam=best;a=greed(lam,-1);b=greed(lam,1)
assert a[0]==b[0]==value
if a[1]>b[1]:a,b=b,a
assert a[1]<=cross<=b[1]
if a[1]==b[1]:ys={j:F(t) for j,t in a[3].items()}
else:
    q=F(cross-a[1],b[1]-a[1]);ys={j:(1-q)*a[3][j]+q*b[3][j] for j in range(len(rows))}
assert all(0<=ys[j]<=r*n for j,(k,r,n,s) in enumerate(rows))
assert sum(ys.values())==T and sum(rows[j][0]*ys[j] for j in ys)==cross
assert sum(rows[j][3]*ys[j] for j in ys)==value
# Explicit endpoint mixture also preserves the original exact prefix classes.
P=[p for p in range(17,5001) if all(p%d for d in range(2,isqrt(p)+1))];S=[p for p in P if p<=149];TT=[p for p in P if p>149]
H=lambda X:sum(F(1,p-1) for p in X)
E=lambda X:(H(X)**2-sum(F(1,(p-1)**2) for p in X))/2
idealT=m*E(TT);e1=m*H(P)-A1S-T;prefix_err=A2S-m*E(S);cross_err=cross-m*H(S)*H(TT)
quota=F('0.0106980844')*m*(2*H(P)+E(P))
allowed=quota-2*e1-prefix_err-cross_err+idealT
print('true prefix A1/A2',A1S,A2S,'true tail A1/A2',T,A2T,'true cross',cross)
print('actual tail-pair ideal',float(idealT),'actual-excess',float(A2T-idealT),'needed tail upper with other three moments fixed',float(allowed),'relative headroom',float((allowed-idealT)/idealT))
print('exact relaxed max tail A2 after fixing true cross and true mean',str(value),float(value),'dual multiplier',lam,'cross bracket',a[1],b[1])
print('relaxed adverse P2 cost after true cross fixed',float(2*e1+prefix_err+cross_err+value-idealT),'over quota factor',float((2*e1+prefix_err+cross_err+value-idealT)/quota))
# Even *exact* full A1,A2 alone (with K integer and cap12) cannot force the
# observed void population. The P2 polynomial upper bound is integer-sharp.
a1=A1S+T;a2=A2S+cross+A2T
p2=F(m)-F(2*a1,3)+F(a2,3)
v=(2*a2-a1+2)//3;n1=3*v-(2*a2-a1);n2=a2-3*v;n0=m-n1-n2-v
assert min(n0,n1,n2,v)>=0 and n1+2*n2+3*v==a1 and n2+3*v==a2
assert n0==p2.numerator//p2.denominator
print('true void',joint[0,0],'P2 integer-sharp void upper',n0,'relaxed K0..3 masses',(n0,n1,n2,v))
