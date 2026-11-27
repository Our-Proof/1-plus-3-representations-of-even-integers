"""Count exact small-prime masks and audit intersections without enumerating target evens."""
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import runpy

A,B=4*10**18,401*10**16
P=510510
T3,T5=P//3,P//5
M11,M13=2310,30030
W=3*5*7*11*13
M7=prod((2,3,5,11,13,17,19,23,29,31,37,41))
separate=4003*10**15
certs=((A,A+(1<<23)),(separate-512,separate))
ps=(3,5,7,11,13)
def multiple(m,l=A,r=B):
    return r//m-(l-1)//m
def unsigned_sign(k):
    return 1 if k%2==0 else -1
def subsets(v):
    for k in range(len(v)+1):
        yield from combinations(v,k)
def exactly(l,r,need,forbid):
    return sum(unsigned_sign(len(F))*multiple(lcm(need,prod(F)),l,r)
               for F in subsets(forbid))
def remain(l,r,D,principal):
    need=2*D
    forbid=[q for q in ps if D%q]
    # Full closure under 11#, T3 and T5. Old 41#/7 includes only 7∤N;
    # its 7|N part is already captured by the principal modulus.
    moduli=(principal,T3,T5,M7)
    return sum(unsigned_sign(len(S))*exactly(l,r,lcm(need,*S),forbid)
               for S in subsets(moduli))
def main():
    print('whole family sizes',*[multiple(m) for m in (T3,T5,P)])
    print('strict missing sizes',multiple(T3)-multiple(P),multiple(T5)-multiple(P))
    print('whole union',multiple(T3)+multiple(T5)-multiple(P))
    for M in (M11,M13):
        print('principal',M,'principal plus two missing and old 7',multiple(M)+multiple(T3)+multiple(T5)-2*multiple(P)+multiple(M7)-multiple(7*M7))
    results=[]
    for S in subsets(ps):
        D=prod(S)
        raw=exactly(A,B,2*D,[q for q in ps if D%q])
        base=remain(A,B,D,M11)
        verified=sum(remain(l,r,D,M11) for l,r in certs)
        results.append((base-verified,D,raw,base))
    results.sort(reverse=True)
    print('covered and unaccounted after classes + standalone',multiple(2)-sum(x[0] for x in results),sum(x[0] for x in results))
    print('class/prefix intersections')
    for l,r in certs:
        print(l,r,multiple(2,l,r),multiple(2,l,r)-sum(remain(l,r,x[1],M11) for x in results))
    for row in results: print('remainder D original after_classes',*row)
    # Cross-check isolated Pocklington witnesses via the supplied transcript,
    # without re-running the old quotient scans.
    hist=Path(__file__).resolve().parents[1]/'005'
    old=runpy.run_path(str(hist/'r02_exceptions.py'))
    pts=[(k*old['M'],p,fs) for k,(p,fs) in old['certificates'].items()]
    pts.append((4009004305743537100,113,[(2,2),(19,2),(13457,2),(78139,2)]))
    def prime(t):return t>=2 and all(t%d for d in range(2,isqrt(t)+1))
    for n,p,fs in pts:
        q=n-p
        f=prod(r for r,_ in fs)
        assert len({r for r,_ in fs})==len(fs) and (q-1)%f==0 and f*f>q
        assert prime(p) and all(prime(r) and pow(g,q-1,q)==1 and gcd(pow(g,(q-1)//r,q)-1,q)==1 for r,g in fs)
        assert n%T3==0 and n%3!=0 and n%T5!=0
        print('archival Pocklington endpoint',n,'=',p,'+',q)
if __name__=='__main__':main()
