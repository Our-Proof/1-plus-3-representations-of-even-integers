"""Window-specific public parameters for a scaled tapered sieve or the pair boxes."""
from decimal import Decimal as D, localcontext
from fractions import Fraction
from math import floor,ceil,isqrt
from pathlib import Path
import sys,json
base=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base/'006'))
import r05_envelopes as env
from r05_refine import parameters
import r08_middle_pairs as boxes

def model(A,B,z,T):
    env.A=A;env.B=B
    with localcontext() as ctx:
        ctx.prec=60
        denominator=ceil(100*(D(B).ln()+D('1e-35')))
        span=int(1000*(D(B).ln()-D('1e-35')))
    scale=Fraction(4284,denominator)
    modes=[('0.1',0),('0.5',0),(1,0),(2,0),(4,0),(8,12),(16,21),(25,31),(32,38),(50,57),(100,108),(200,210),(500,510),(1000,1010)]
    if T not in [v for v,y in modes]:
        modes.append((T,T+6))
    root={}
    for low,name in [(True,'low'),(False,'high')]:
        coeff=[]
        for t,y in modes:
            n,c,s=env.envelope(T,t,y,low)
            coeff.append([str((floor if low else ceil)(int(n)*scale)),ceil(c*scale),ceil(s*scale)])
        root[name]=coeff
    sqrt=isqrt(B)+1
    cubes=0
    for k in range(3,B.bit_length()+1):
        a,b=1,2
        while b**k<=B:b*=2
        while b-a>1:
            m=(a+b)//2
            if m**k<=B:a=m
            else:b=m
        cubes+=a
    root.update(T=T,z=z,span=span,end=str(B),denominator=denominator,
                squares=sqrt,cubes=cubes,powers=sqrt+cubes)
    return root

def main():
    mode=sys.argv[1];A,B,z=map(int,sys.argv[2:5])
    if mode=='ab':
        boxes.B=B
        data=boxes.data(z,16,64,compact=True)+[str(B-1),z]
    elif mode in ('lower','lower-band'):
        data=model(A,B,z,int(sys.argv[5]))
        if mode=='lower-band':
            data['powers']+=65
            data['cubes']+=65
    elif mode=='primes':
        data=parameters(32,z,38)['primes']
    else:raise ValueError(mode)
    print(json.dumps(data,separators=(',',':')))
if __name__=='__main__':main()
