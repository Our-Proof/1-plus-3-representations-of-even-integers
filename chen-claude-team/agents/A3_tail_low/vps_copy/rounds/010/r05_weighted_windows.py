"""Exact weighted RV-collision certificate and directed finite-scale window bounds."""
from fractions import Fraction as F
from math import prod, ceil
from r05_dyadic import log, Xmin, decimals
from r05_rv_small import factors
U=4096
C=F(1320324,10**6)
RV=[(24,0),(25,1),(26,2),(27,3),(28,4),(29,5),(31,6),(34,7),(36,F(15,2)),(42,8),(44,F(81,10)),(48,F(82,10)),(60,F(83,10))]
# Broadbent et al. v2 Table 14: component caps (positive error M, negative error m).
THETA=[(40,F('1.9338e-8'),F('2.1482e-8')),(45,F('1.0907e-8'),F('1.1084e-8')),
       (50,F('1.1199e-9'),F('1.1344e-9')),(60,F('1.2215e-11'),F('1.2312e-11')),
       (70,F('2.7923e-12'),F('2.7930e-12')),(80,F('2.6108e-12'),F('2.6108e-12')),
       (90,F('2.5213e-12'),F('2.5213e-12')),(100,F('2.4530e-12'),F('2.4530e-12')),
       (200,F('2.1815e-12'),F('2.1816e-12')),(300,F('2.0902e-12'),F('2.0903e-12'))]
T19=log(10**19)[0]

def kernel():
    anchors=[a for a in range(3,U+1,2) if len(factors(a)) in (1,2)]
    weights=[(8 if a%7==0 else 5)*(3 if a%3==0 else 1)*(2 if a%5==0 else 1) for a in anchors]
    W=sum(weights);V=sum(w*w for w in weights)
    # Each coefficient of A(z)A(z^-1) is <= V by Cauchy. Exact digit products.
    digit=4; assert V<256**digit
    a=bytearray(digit*(U+1)); b=a.copy()
    for x,w in zip(anchors,weights):
        a[digit*x:digit*(x+1)]=w.to_bytes(digit,'little')
        b[digit*(U-x):digit*(U-x+1)]=w.to_bytes(digit,'little')
    coeff=(int.from_bytes(a,'little')*int.from_bytes(b,'little')).to_bytes(digit*(2*U+1),'little')
    def count(h):return int.from_bytes(coeff[digit*(U+h):digit*(U+h+1)],'little')
    assert count(0)==V
    assert all(count(h)==count(-h) for h in range(1,U+1))
    assert all(count(h)==0 for h in range(1,U+1,2))
    assert 2*sum(count(h) for h in range(2,U,2))+V==W*W
    T=F(0)
    for h in range(2,U,2):
        S=prod(F(q-1,q-2) for q in set(factors(h))-{2})
        T+=count(h)*S
    print('anchors W V T',len(anchors),W,V,T,flush=True)
    print('V/W² and T/W²',decimals(F(V,W*W)),decimals(T/(W*W)),flush=True)
    return F(V,W*W),F(ceil(T/(W*W)*10**12),10**12)

def band(kernel,lmin,lmax,r0,r1):
    """X/r1<=H<=X/r0; lmin<=log X<=lmax; X>=Xmin. 1/10 log boxes."""
    v,t=kernel;c=F(ceil(log(r1)[1]*10**8),10**8);b=F(ceil(log(1+F(1,r0))[1]*10**8),10**8);best=F(1);worst=None
    for i in range(10*lmin,10*lmax):
        l=F(i,10);u=F(i+1,10)
        _,M,m=[row for row in THETA if l>=row[0]][-1]
        e=F(U*r1,Xmin)+(M+m)*r1+m
        if u+b<T19:
            e=min(e,F(U*r1,Xmin)+F('1.95e-9')*r1)
        av=[A for h,A in RV if l-c>=h]
        if not av or e>=1:return F(0),(l,u,e)
        A=av[-1]
        den=v*(u+b)/(1-e)+16*C*t*(u+b)**2/((l-c)*(l-c+A)*(1-e)**2)
        lower=2/den/(1+F(2*r1,Xmin))
        if lower<best:best,worst=lower,(l,u,A)
    return best,worst

if __name__=='__main__':
    k=kernel()
    for l,u,ratios in ((42,67,(1,10,100,1000,1500,2000,10000,100000,10**6,10**7)),
                       (67,100,(1,10,100,1000,10000,50000,100000,10**6,10**7,10**8)),
                       (100,200,(1,10,100,1000,10000,100000,10**6,1500000,10**7,10**8,10**9)),
                       (200,320,(1,10,100,1000,10000,100000,10**6,10**7,10**8,10**9,2*10**9,10**10))):
        print('log boxes',l,u,flush=True)
        best=F(1)
        for r0,r1 in zip(ratios,ratios[1:]):
            f,where=band(k,l,u,r0,r1)
            best=min(best,f)
            print(r1,'band',decimals(f),'cumulative',decimals(best),'worst',where,flush=True)
            if (l,r1) in {(42,2000),(67,50000),(100,1500000),(200,2*10**9)}:
                assert best>F(1,10)
