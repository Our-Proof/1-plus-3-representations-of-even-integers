"""Uncoloured conversion discrepancies for a true squarefree ±1 linear upper sieve."""
from decimal import Decimal as D
from functools import lru_cache
from r04 import D as _D
from r04_450_bands import rectangle,U
from r04_switch import main


@lru_cache(None)
def geometry(s,e,a,b,d):
    # Reuse only the true W/p1 norm geometry and low-character raw W5
    # sums. The dummy colour callbacks produce no used error estimates.
    gs=[];layers=[];rows=[]
    rectangle(s,e,D('.42'),a,b,lambda *_:D(1),True,lambda *_:D(1),rows,d,new_low_lee=True,medium_geometry=gs,layer_diagnostic=layers,adaptive_layers=True)
    assert len(gs)==2
    return gs,sum(v*raw for v,W0,Wm,Wp,W5,raw,early,left,right,x,pcap in layers)


def errors(s,e,t,width,b='.3332',a='.093',cut='.12'):
    S,E,t,delta,b,a,k=map(D,(s,e,t,width,b,a,cut))
    assert 220<=S<=E<=350 and 0<k<=D('.185')<t<D('.5')
    assert b*S>=72 and S/3>=72
    ell=(1+delta).ln();gamma=(delta+(-b*S).exp()).sqrt()+D('1e-30')
    V=(t-k)*E;E1=D('1.297')
    O1=lambda v:E1*(1+v/2)
    C0=2*E1*((t-D('.5'))*S).exp()+gamma*O1(V)*(-k*S).exp()
    Cm=E1*(1+3*V/2+V*V/4);Cp=gamma*Cm
    gs,W5=geometry(S,E,a,b,delta)
    high=(1+delta)*E**2/U*sum(w*(C0*g0+Cm*gm+Cp*gp) for w,(g0,gm,gp) in zip((D('.5'),D(1)),gs))
    up=(1+delta)*S**2/U
    # Use the wider .100 Lee product for every layer. True low conductors
    # have no colour weights, hence their cardinality is at most N^k.
    low=up*S**2/(a*S)*O1(t*E)*((k-D('.25'))*S).exp()*D('.100')*W5
    # Preserve the previous full three-colour restoration bound; it also
    # upper-bounds every uncoloured squarefree coefficient.
    def marked(ex):
        v=(t-ex)*S
        if v<0:return D(0)
        oh=D('2.05')*(1+3*v/2+3*v*v/8+v**3/48)
        return D('4.537')*oh*(-ex*S).exp()/(ex*S)
    sixth=up*sum(w*(1+(r-b)*S/ell)*(D('8.792')*delta*marked(a)/(a*S**2)+marked(b)) for w,r in ((D('.5'),(1-a)/2),(D(1),(1-b)/2)))
    return high+low+sixth+D('1e-12'),high,low,sixth


def total(s,e,t,width,coefficient,b='.3332',a='.093',cut='.12'):
    # coefficient is the given actual model upper F/(2b); multiply once
    # by the uniform sieve product relative error, inclusive of N factors.
    S,E,t,delta,b,a=map(D,(s,e,t,width,b,a));coefficient=D(coefficient)*(1+D('1e-12'))
    wy=b*S;x=wy.exp();m=D('.12')*wy*(-wy/2).exp()
    assert max(m+1/(b*(x-1)),(1+m)*(1/(x-2)).exp()-1)<D('1e-12')
    positive=main(S,E,t,delta,b=b,a=a,strong_strip=True,average_bins=True,variable_strip=True,strong_first=True,local_main_moment=True,linear_coefficient=coefficient)
    err=errors(S,E,t,delta,b,a,cut)
    return positive+err[0]+D('1e-12'),positive,err

if __name__=='__main__':
    from sys import argv
    print(total(*argv[1:]))
