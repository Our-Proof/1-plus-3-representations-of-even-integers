"""Store enclosing true c endpoints and lower exponential thresholds for weight layers."""
from decimal import Decimal as D,localcontext
from fractions import Fraction
from pathlib import Path
from bisect import bisect_left
from math import ceil
import json,sys
base=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base/'006'))
from r08_middle_pairs import data

def config(A,B,z,T,astep=24,cstep=96,bstep=160):
    import r08_middle_pairs as boxes
    boxes.B=B
    maxb,e,pi,g=data(z,astep,cstep,compact=True)
    exact=maxb+maxb//cstep+16
    low=[]
    for x,u in zip(e,pi):
        if x<=exact:v=u
        else:
            k=x.bit_length()-1
            a=Fraction(x-2**k,x+2**k)
            h=k*Fraction(693148,10**6)+2*(sum(a**j/j for j in (1,3,5,7,9))+a**11/(11*(1-a*a)))
            v=int(x/(h-1))
        low.append(max(low[-1] if low else 0,v))
    right=[e[min(len(e)-1,bisect_left(low,v))] for v in pi]
    with localcontext() as ctx:
        ctx.prec=75
        K=D(ceil(100*(D(B).ln()+D('1e-35'))))/100
        levels=list(range(0,900000,25000))+[900000,925000,940000,950000,960000,965000,970000,975000,980000,983000,986000,989000,992000,994000,996000,998000,999000,1000000]
        layers=[]
        for j,(u,v) in enumerate(zip(levels,levels[1:])):
            # Strictly lower than exp(K*u/1e6) including its roundoff.
            x=K*u/1000000;t=D(1);s=t
            for n in range(1,141):
                t=t*x/n;s+=t
            layers.append([u,v-u,str(max(0,int(s-D('1e-25'))))])
    return dict(A=str(A),B=str(B),maxb=maxb,z=z,T=T,bstep=bstep,e=e,pi=pi,right=right,g=g,layers=layers)
if __name__=='__main__':print(json.dumps(config(*map(int,sys.argv[1:])),separators=(',',':')))
