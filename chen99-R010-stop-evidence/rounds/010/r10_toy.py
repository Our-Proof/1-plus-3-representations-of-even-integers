"""Check the grouped stop/keep selector against all ordered prime prefixes exactly."""
from fractions import Fraction as F
from functools import cache
from itertools import permutations
from math import factorial, prod
bins=((5,7,11),(13,17,19,23))
tags=(2,3)
g=lambda p:F(1,p-1)

def model(upper,scale):
    def terminal(e,b):
        return F(7+e*2+b*b,59)
    def failure(i):
        return F(scale+5*i,19)
    choices={}
    @cache
    def bound(i,e,b):
        if i<0:return terminal(e,b)
        M=sum(map(g,bins[i])); cost=F(0)
        for n in range(len(bins[i]),0,-1):
            parity=e^(n%2)
            child=bound(i-1,parity,b+n*tags[i])+M*cost/(n+1)
            stop=(parity==upper) and failure(i)<child
            choices[i,e,b,n]=stop
            cost=failure(i) if stop else child
        return bound(i-1,e,b)+M*cost
    B=bound(len(bins)-1,0,0)
    @cache
    def exact(i,e,b):
        if i<0:return terminal(e,b)
        total=exact(i-1,e,b)
        for n in range(1,len(bins[i])+1):
            if any(choices[i,e,b,m] for m in range(1,n)):break
            ending=choices[i,e,b,n]
            value=failure(i) if ending else exact(i-1,e^(n%2),b+n*tags[i])
            for seq in permutations(bins[i],n):
                if all(a>z for a,z in zip(seq,seq[1:])):
                    total+=prod(map(g,seq))*value
        return total
    real=exact(len(bins)-1,0,0)
    assert B>=real>0
    return real,B,sum(choices.values())
if __name__=='__main__':
    for z in (4,17,83):
        for p in (0,1):
            x,y,n=model(p,z)
            print(p,z,n,float(x),float(y),flush=True)
