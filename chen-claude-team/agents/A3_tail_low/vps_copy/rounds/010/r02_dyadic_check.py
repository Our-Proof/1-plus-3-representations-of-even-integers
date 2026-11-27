"""A one-interval, BMOR-only rational check of the low-end dyadic 1/10 test."""
from fractions import Fraction as F
from math import gcd,factorial
from pathlib import Path
W=15015;D=108763933;MIN=2*10**18
aux=[17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]
pairs={19:(18,13),23:(22,10),29:(28,7),31:(30,7)}
def exp_bounds(x):
    s=sum(x**k/factorial(k) for k in range(180))
    return s,s+x**180/factorial(180)/(1-x/181)
def run(common_graph=True):
    assert exp_bounds(F(37))[1]*101<MIN
    assert exp_bounds(F(98,25))[1]*2<101
    # log p <= 67-log(101/2) < 63.08 and log p >=37.
    norm=F(2*MIN,MIN+2)/(101*F(1577,25))
    span=1-F(D,MIN)
    # theta on this interval by the two unit residues modulo 3.
    single=F(3,840*37)
    unweighted=(273 if common_graph else 276)*(span-2*single)
    print('primary ratio floor e12',int(norm*unweighted*10**12))
    out={}
    for pos,q in enumerate(aux[1:],1):
        K,cap=(18,13) if common_graph else pairs.get(q,(31,6))
        index={(-2*W*k)%q:k for k in range(1,K+1)}
        assert len(index)==K and 0 not in index
        bads=[a for a in range(1,q) if a not in index]
        forbidden=F(len(bads),q-1);nb=len(bads)
        # Enumerate every reduced p-class; test the actual decoding rule.
        for r in aux[:pos]:
            qr=q*r
            offenders=[a for a in range(1,qr) if gcd(a,qr)==1 and a%q in index and
                       (a+2*W*index[a%q])%r==0]
            assert len(offenders)==K-K//r
            forbidden+=F(len(offenders),(q-1)*(r-1))
            nb+=len(offenders)
        theta=span*(1-forbidden)-(2+nb)*single
        assert theta>0
        unweighted+=cap*theta
        out[q]=norm*unweighted
        print(q,K,cap,nb,'floor of ratio e12',int(out[q]*10**12))
    assert out[41]<F(1,10)<out[43]
    return out
if __name__=='__main__':
    for common in (False,True):
        print('single common primary shift graph',common)
        run(common)
