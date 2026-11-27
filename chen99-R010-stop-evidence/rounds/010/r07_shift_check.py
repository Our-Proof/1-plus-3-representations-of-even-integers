"""Bonferroni density and the centered shift kernel, independently checked."""
from fractions import Fraction as F
from math import isqrt,prod,ceil
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'009'))
from r08_drift_exact import logs

def primes(z):
    return [p for p in range(2,z+1) if all(p%i for i in range(2,isqrt(p)+1))]
def c(mod):
    assert 3<=mod<=100000
    return F(1,840 if mod<=10000 else 160)
def density(good,L):
    e1=sum(F(1,p-1) for p in good)
    e2=sum(F(1,(p-1)*(q-1)) for i,p in enumerate(good) for q in good[:i])
    error=sum(c(p) for p in good)+sum(c(p*q) for i,p in enumerate(good) for q in good[:i])
    return 1-e1+e2+error/L
def universal(stop,L):
    q=[p for p in primes(stop) if p>=11]
    assert sum(F(1,p-1) for p in q)<1
    upper=10**19
    return max((density(q[k:],L),k) for k in range(len(q)+1) if 210*prod(q[:k])<=upper)
def test():
    for stop,L in ((151,22),(163,27),(173,35)):
        beta,k=universal(stop,L)
        print(stop,L,k,ceil(1000000*beta),'millionths')
    d=2600000000000000//210*210
    x=406*10**16//210*210-2
    ld=logs(d+1)[0]
    lx=logs(x)[1]
    old=(d+1+d*(1+logs(F(x,d))[1])/ld)/F('42.84')
    better=(d+1+d*(logs(lx/ld)[1]+1/ld))/F('42.84')
    assert better<old
    print('unscaled old and improved weighted bills',ceil(old),ceil(better))
    # On tiny intervals rebuild both Bonferroni and the true shift one prime at a time.
    checked=0
    P=primes(400)
    for n in (210,2310,2730,46410):
        q=[v for v in (11,13,17,19,23) if n%v]
        for p in P:
            if n<=p:continue
            k=sum((n-p)%e==0 for e in q)
            assert int(not k)<=1-k+k*(k-1)//2
            if all((n-p)%e for e in (11,13,17,19,23)):
                assert not k
            for delta in (0,30,69,70):
                D=70
                if p<=delta+1:assert p<=D+1
                elif p>D+1:assert F(p,p-delta)<=F(p,p-D)
                else:assert F(p,p-delta)<=p
            checked+=1
    print('local prime/target configurations',checked)
if __name__=='__main__':test()
