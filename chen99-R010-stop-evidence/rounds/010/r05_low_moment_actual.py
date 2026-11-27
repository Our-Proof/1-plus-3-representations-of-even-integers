"""Exact signed first/second hit-moment deviations on a true original geometry cell."""
from math import isqrt,prod,gcd
from bisect import bisect_right
from collections import Counter
from itertools import combinations
from fractions import Fraction as F
from functools import cache
N=4*10**18+12;H=4*10**18-5001;z=5000;W=15015;Q=(3,5,7,11,13)
# Original db=32, dc=128, da=512 lower geometry, choose c-bin containing 50000.
def grid(top,den):
    e=[z]
    while e[-1]<top:e.append(min(top,e[-1]+max(1,e[-1]//den)))
    return e
ma=1587401
while (ma+1)**3<=H:ma+=1
while ma**3>H:ma-=1
be=grid(isqrt(H//(z+1)),32);ce=grid(H//(z+1)**2,128);ae=sorted(set(grid(ma,512)+[x for x in be if x<=ma]))
ci=bisect_right(ce,50000);cl,ch=ce[ci-1:ci+1];bi=bisect_right(be,cl)-1;bl,bh=be[bi-1:bi+1];ah=ae[bisect_right(ae,min(ma,bl,H//(bh*ch)))-1]
assert (ah,bl,bh,cl,ch)==(47138,47138,48611,49857,50246)
assert ah*bh*ch<=H and z<ah<=bl<bh<=cl<ch
sieve=bytearray(b'\1')*(ch+1);sieve[:2]=b'\0\0'
for p in range(2,isqrt(ch)+1):
    if sieve[p]:sieve[p*p::p]=b'\0'*((ch-p*p)//p+1)
S=tuple(p for p in range(17,5001) if sieve[p]);assert len(S)==663 and all(N%p for p in S)
assert gcd(N,W)==1
A=[p for p in range(z+1,ah+1) if sieve[p]];B=[p for p in range(bl+1,bh+1) if sieve[p]];C=[p for p in range(cl+1,ch+1) if sieve[p]]
print('target',N,'geometry',z,ah,bl,bh,cl,ch,'true list populations',len(A),len(B),len(C),flush=True)
div=[(prod(p for j,p in enumerate(Q) if mask>>j&1),(-1)**mask.bit_count()) for mask in range(32)]
@cache
def Fh(h):
    # Absolutely exact inclusion-exclusion over the original base wheel.
    # For fixed b,c, an h-hit together with all d|W exclusions occurs iff
    # a == N/(bc) mod dh.  There is one reduced class as all factors >5000.
    total=0
    for d,sign in div:
        f=d*h
        if f==1:cnt=len(A)*len(B)*len(C)
        else:
            hist=Counter(p%f for p in A)
            bs=[N*pow(b,-1,f)%f for b in B];cs=[pow(c,-1,f) for c in C]
            cnt=sum(hist.get(u*v%f,0) for u in bs for v in cs)
        total+=sign*cnt
    assert 0<=total<=len(A)*len(B)*len(C)
    return total
m=Fh(1);assert m>0;print('exact ordinary-wheel mass',m,flush=True)
# Same raw p/q subsets used in prior uniform first-moment study.
P=(17,19,23,29)
A1=A2=0
for p in P:
    f=Fh(p);A1+=f;print('first h',p,'F_h',f,'signed deficiency m/phi-F',F(m,p-1)-f,flush=True)
for p,q in combinations(P,2):
    h=p*q;f=Fh(h);A2+=f;print('second h',h,'F_h',f,'signed excess F-m/phi',f-F(m,(p-1)*(q-1)),flush=True)
E1=sum(F(1,p-1) for p in P);E2=sum(F(1,(p-1)*(q-1)) for p,q in combinations(P,2))
e1=m*E1-A1;e2=A2-m*E2
assert e1 or e2
print('partial true A1,A2',A1,A2,'ideal e1,e2',str(e1),str(e2),'decimal',float(e1),float(e2))
print('partial P2 adverse weighted error signed/excess only',float(2*e1+e2),float(2*max(0,e1)+max(0,e2)))
print('relative partial e1,e2',float(e1/(m*E1)),float(e2/(m*E2)))
# Exact identity check for a tiny independently enumerated subbox, not required for bulk proof.
for h in (1,17,17*19):
    aa=A[:33];bb=B[:11];cc=C[:7]
    true=sum(1 for a in aa for b in bb for c in cc if gcd(N-a*b*c,W)==1 and (N-a*b*c)%h==0)
    inc=sum(sign*sum(1 for a in aa for b in bb for c in cc if (N-a*b*c)%(h*d)==0) for d,sign in div)
    assert true==inc
