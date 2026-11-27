"""Rigorous auxiliary-mask ideal budget with two alternative quadratic hit polynomials.
Branch-and-bound uses directed fixed-point H,E,x and a convex endpoint bound for Q1,
so it does not assume the minimum of the two polynomials is monotone under deletions.
"""
from fractions import Fraction as F
from math import isqrt,prod
from pathlib import Path
import re,sys
B=4010000000000000000;M=10002439021859074;L=4823410944433939-20000;S=10**18
P=[p for p in range(17,5001) if all(p%d for d in range(2,isqrt(p)+1))];x=[F(1,p-1) for p in P];H=sum(x);E=(H*H-sum(t*t for t in x))/2
floor=lambda v:v.numerator*S//v.denominator
ceil=lambda v:-(-v.numerator*S//v.denominator)
HL=floor(H);EH=ceil(E);XL={p:floor(t) for p,t in zip(P,x)};XU={p:ceil(t) for p,t in zip(P,x)};VU={p:ceil(t*t) for p,t in zip(P,x)}

def b1n(T,V):return 2*S*S-2*HL*S+2*EH*S+2*(S-HL)*T+T*T+V*S
def b2n(T,V):return 6*S*S-4*HL*S+2*EH*S+2*(2*S-HL)*T+T*T+V*S
def fee(tlo,thi,v):
    u1=max(b1n(tlo,v),b1n(thi,v));u2=b2n(thi,v)
    return -(-M*min(3*u1,u2)//(6*S*S))

def refunds(maxp):
    f={}
    for line in Path(__file__).with_name('r02_aux_refunds.txt').read_text().splitlines():
        m=re.search(r'\) (\d+) (\d+) ',line)
        if m:
            p,n=map(int,m.groups())
            if p<=maxp:f[p]=n
    assert 17 in f
    return f

def greedy(pr,t,v,seq):
    g=[]
    for p in seq:
        if 2*pr*p>B:break
        pr*=p;t+=XU[p];v+=VU[p];g.append(p)
    return t,v,g

def run(cut,maxrefund=113,limit=500000):
    A=refunds(maxrefund);known=sorted(A);unknown=[p for p in P if p>=cut and p not in A];assert not unknown or unknown[0]>known[-1]
    allseq=known+unknown;best=(10**100,[],[]);nodes=prunes=0
    def visit(i,pr,tlo,thi,v,refund,f):
        nonlocal best,nodes,prunes
        nodes+=1
        if nodes>limit:raise RuntimeError('node cap')
        # Any unknown subset, or no unknowns, is covered by a convex endpoint maximum.
        tmax,vmax,g=greedy(pr,thi,v,unknown)
        margin=L+refund-fee(tlo,tmax,vmax)
        if margin<best[0]:best=(margin,f[:],g)
        # All remaining known subsets: their refunds are nonnegative, dropping them is safe for pruning.
        t2,v2,_=greedy(pr,thi,v,known[i:]+unknown)
        lower=L+refund-fee(tlo,t2,v2)
        if lower>=best[0]:prunes+=1;return
        for j in range(i,len(known)):
            p=known[j]
            if 2*pr*p>B:break
            visit(j+1,pr*p,tlo+XL[p],thi+XU[p],v+VU[p],refund+A[p],f+[p])
    complete=True
    try:visit(0,1,0,0,0,0,[])
    except RuntimeError:complete=False
    print('cut, refund max, complete, nodes, prunes',cut,maxrefund,complete,nodes,prunes)
    print('worst directed a priori lower margin, known subset, unknown greedy bound',*best)
    f,g=best[1:];T=sum(F(1,p-1) for p in f+g);V=sum(F(1,(p-1)**2) for p in f+g);h=H-T;e=E-T*h-(T*T-V)/2
    actual=L+sum(A[p] for p in f)-M*min(1-h+e,1-F(2,3)*h+e/3)
    print('specific greedy mask ideal margin floor',actual.numerator//actual.denominator)
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 127,int(sys.argv[2]) if len(sys.argv)>2 else 113,int(sys.argv[3]) if len(sys.argv)>3 else 500000)
