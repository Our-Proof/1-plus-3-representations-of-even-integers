"""Normalized size of Selberg lcm coefficients near their maximum support."""
from decimal import Decimal as D,getcontext
from math import isqrt,prod
from fractions import Fraction as Q

getcontext().prec=50
ps=[p for p in range(3,1001,2) if all(p%i for i in range(2,isqrt(p)+1))]
assert prod(Q(p-1,p-2) for p in ps)<Q(9354,1000)

def head(L,t,guard=5,two_colour=False,extended=False,by_layer=False,mean_gcd=False,align_top=False,third_ratio=False,conductor='.205'):
    L,t=D(L),D(t); C=D('9.354')*((1+t)*L/(998*D(1000).ln())).exp()
    guard=D(guard)
    Rlog=t*L/2; out=D(0); layers=[]; remainder=D(0)
    geometric=D(2)**(-D(4)/9)
    ln2h=D(2).ln()+t*L
    ratio=(D(2)/3)*(D(3)/8*ln2h+3)**D('1.5')/D(6).sqrt()*D(40320).sqrt()/(D(4)/9*ln2h+8)**4
    v0=(D(0) if align_top else D(2).ln())+D(conductor)*L
    cross2=(D(2)/3)*(D(3)/8*v0+3)**D('1.5')/D(6).sqrt()*D(40320).sqrt()/(D(4)/9*v0+8)**4
    cross34=(D(2)/3)*(-5*v0/72).exp()*(D(3)/8*v0+2)/D(2).sqrt()*D(5040).sqrt()/(D(4)/9*v0+7)**D('3.5')
    for j in range(60):
        cap=1<<(j+1); u=D(cap).ln(); primorial=1; val=D(1); M=(guard+u/2)**2
        for p in ps:
            if primorial*p>cap: break
            primorial*=p;val*=D(p-1)/D(p-2)
            M=max(M,val*(guard+(u-D(primorial).ln())/2)**2)
        factor=min(1,C*M/Rlog**2)
        third=factor
        if two_colour and j<(32 if extended else 12):
            # P_g/2^omega(g) <= 1 for each odd squarefree g.
            # Sum over all positive odd integers as an upper bound.
            # An integral upper bound on a decreasing positive function,
            # with the odd spacing two, pays its first atom separately.
            a=guard
            first=(a+u/2)**2
            integral=cap*(a*a+a+D('.5'))-first-(a+u/2)-D('.5')
            colour=C*(first+integral/2)/Rlog**2
            if mean_gcd:
                from r10_shell import weighted_gcd
                colour=min(colour,C*weighted_gcd(u,j,guard)/Rlog**2)
            if colour*(max(cross2,cross34) if extended else 1)<=1:
                if colour*ratio<=factor:
                    factor=colour*ratio
                    third=min(1,colour*cross34)
        out+=D(2)**(-j-1)*factor
        remainder+=geometric**(j+1)*third
        layers.append(factor)
    if by_layer:
        return layers
    if third_ratio:
        assert align_top
        return (1-geometric)*remainder+geometric**61+D('1e-35')
    return (out+D(2)**(-60))*(D(3)/8 if align_top else 1)+D('1e-40')
