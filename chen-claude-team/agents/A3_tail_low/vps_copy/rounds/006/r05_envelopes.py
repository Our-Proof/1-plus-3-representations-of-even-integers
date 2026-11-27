"""Nested trapezoidal majorants and minorants for one common prime measure."""
from decimal import Decimal as D, localcontext
from fractions import Fraction
from math import ceil, floor
from r05_trapezoid import A, B
from r05_refine import parameters,integer_replay,primes
import json
import sys


def envelope(base,T,Y,low):
    with localcontext() as ctx:
        ctx.prec=60
        t=D(str(T)); t0=D(base)
        if t<=t0 and low or t>=t0 and not low:
            xRatio=t/(t+2)       # common right endpoint
        else:
            xRatio=t0/(t0+2)     # common left end of the taper
        d=2/t
        pi=D('3.14159')
        beta=((1+d)**D('1.5')+1)/d
        alpha=2*((1+d)**D('1.5')-1)/(3*d)
        if Y==0:
            a=beta*D('.5375'); b=-beta*D('1.0355'); c=beta*D('5.3879')
        else:
            y=D(Y); ell=(y/(2*pi)).ln()+D('1e-35')
            k=(beta-2*pi*alpha)/y+D('1e-35')
            assert k>0 and y>=7
            a=alpha*(ell/pi+D('1.067')+2/y)+k*(1/pi+D('.920')/y)
            b=alpha*(ell**2/(2*pi)+2/y*(ell+1)-D('1.633')-D('.460')/y+D('1.446')/y**2)+k*((1/pi+D('.920')/y)*ell+1/pi+D('5.220')/y)
            c=alpha*D('7.834')+k*D('1.186')/y
        den=D('42.84')
        top=(D(B)*xRatio).sqrt()+D('1e-35')
        edge=top if b>=0 else (D(A-2)*xRatio).sqrt()-D('1e-35')
        plain=ceil(edge*(b+D('1e-30'))/den)+1000
        degree=ceil(top*(c+D('1e-30'))/den)+1
        slope=ceil(top*(a+D('1e-30'))/(den*1000))+1
        # Choose an exact rational area, with the common factor (A-2)/(N-2).
        rt=Fraction(t); rr=rt/(rt+2) if (t<=t0 and low or t>=t0 and not low) else Fraction(base,base+2)
        ma=Fraction(A-2)*rr*(1+1/rt)*25/1071
        num=floor(ma)-degree if low else ceil(ma)+degree
        return [str(num),plain,slope]


if __name__=='__main__':
    base,z=map(int,sys.argv[1:3])
    profile=parameters(32,z,38)
    items=[('0.1',0),('0.5',0),(1,0),(2,0),(4,0),(8,12),(16,21),(25,31),(32,38),(50,57),(100,108),(200,210),(500,510),(1000,1010)]
    for lo,name in [(True,'low'),(False,'high')]:
        profile[name]=[envelope(base,t,y,lo) for t,y in items]
    if len(sys.argv)>3:
        assert sys.argv[3]=='--check'
        print(integer_replay(profile,set(primes(int(sys.argv[4])))|set(map(int,sys.argv[5:])),z))
    else:
        print(json.dumps(profile,separators=(',',':')))
