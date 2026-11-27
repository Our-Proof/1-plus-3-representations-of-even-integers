"""One-sided tapered AP measure with the extra factor t/(N-2)."""
from decimal import Decimal as D, localcontext
from fractions import Fraction
from math import ceil
from r05_refine import parameters,integer_replay
from r05_trapezoid import A,B,primes
import json,sys


def linear(tau,y,z,alpha=D(1)):
    p=parameters(tau,z,y)
    with localcontext() as ctx:
        ctx.prec=60
        t=D(tau); yy=D(y)
        delta=2/t
        rr=t/(t+2)
        a0=rr**alpha*((1+delta)**(alpha+D('1.5'))-1)/((alpha+D('1.5'))*delta)
        b0=rr**alpha*((1+delta)**(alpha+D('1.5'))+1)/delta
        pi=D('3.14159')
        ell=(yy/(2*pi)).ln()+D('1e-35')
        k=(b0-2*pi*a0)/yy+D('1e-35')
        assert k>0 and yy>=7 and tau<500
        a=a0*(ell/pi+D('1.067')+2/yy)+k*(1/pi+D('.920')/yy)
        b=a0*(ell**2/(2*pi)+2/yy*(ell+1)-D('1.633')-D('.460')/yy+D('1.446')/yy**2)+k*((1/pi+D('.920')/yy)*ell+1/pi+D('5.220')/yy)
        c=a0*D('7.834')+k*D('1.186')/yy
        den=D('42.84')
        root=(D(B)*rr).sqrt()+D('1e-35')
        lower=(D(A-2)*rr).sqrt()-D('1e-35')
        slope=ceil(root*(a+D('1e-30'))/(den*1000))+1
        plain=ceil((root if b>=0 else lower)*(b+D('1e-30'))/den)+5000
        degree=ceil(root*(c+D('1e-30'))/den)+1
        M=D(A-2)*(1-rr**(alpha+2))/((1-rr)*(alpha+1)*(alpha+2)*den)
        p.update(mass=str(int(M-D('1e-25'))),slope=slope,plain=plain,degree=degree)
    return p


if __name__=='__main__':
    t,y,z=map(int,sys.argv[1:4])
    p=linear(t,y,z,D(sys.argv[4]) if len(sys.argv)>4 else D(1))
    if len(sys.argv)>5:
        print(integer_replay(p,set(primes(int(sys.argv[5]))),z))
    else:
        print(json.dumps(p,separators=(',',':')))
