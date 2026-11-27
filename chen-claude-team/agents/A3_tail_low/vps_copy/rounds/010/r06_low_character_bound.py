"""Actual low-conductor Lee coefficients for the separated h-weight.
Uses the round-010 r06 two-sum proof and the wide 220--350 residual guards.
Return (early-half/full-region multiplier, late-half multiplier).
"""
from decimal import Decimal as D,localcontext
from functools import lru_cache

@lru_cache(maxsize=65536)
def fifth_constants(S,k0,delta,a='.093',b='.326',w_left=None,w_right=None,p1_min=None,p1_cap_floor=None,E=None):
    with localcontext() as ctx:
        ctx.prec=50
        S,k0,delta,a,b=map(D,(S,k0,delta,a,b))
        assert 220<=S<=350 and 0<k0<=D('.185') and D('.001')<=delta<=D('.015')
        assert delta<=D('.01') or (E is not None and S<=D(E)<=230)
        assert D('.090')<=a<b and D('.326')<=b<=D(1)/3
        pi=D('3.14159265358979323846264338327950288')
        H=sum(D(1)/j for j in range(1,33))+D('1e-35')
        pad=D('1e-8'); ell=(1+delta).ln()
        # Top exponents of the true weighted long/short columns.
        wl=b if w_left is None else D(w_left)
        wr=(1-a)/2 if w_right is None else D(w_right)
        x=a if p1_min is None else D(p1_min)
        assert b<=wl<=wr<1 and a<=x<=D(1)/3
        longtop=1-x-wl;shorttop=wr+ell/S
        extra=D(0)
        if p1_cap_floor is not None:
            # P*(W) is the same upper cap used in B(P*) below the matrix.
            # layer-cake of log(P*/p1) and the inverse-prime-root count:
            # sum p1^-1/2 log(P*/p1) <= [2/(1-2/(aL))] B(P*).
            pcap=max(x,D(p1_cap_floor))
            assert pcap<=D(1)/2 and a*S>2
            longtop=1-wl-pcap
            extra=2/(8*pi*S*(1-2/(a*S)))
        assert longtop>0
        J=longtop/(8*pi)+k0/(2*pi)+D('10.3')/S+pad+extra
        short=2*(shorttop/(8*pi)+k0/(2*pi)+D('10.3')/S)+pad
        # The same broad endpoint/ordering remainder proof uses T*=N^.185.
        # The .001 additive allowance dominates the two negative-exponent tails.
        main=(1+delta)/(1-2*(-S).exp())*J*(D(5)/3+2*H/S+pad)+D('.001')
        tail=(1+delta)*(2*J+pad)
        return (D('2.512')*short*main+D('1e-30'),D('2.512')*short*tail+D('1e-30'))

if __name__=='__main__':
    for S,k in ((220,'.185'),(220,'.165'),(230,'.185'),(230,'.165')):
        p,q=fifth_constants(S,k,'.01')
        assert p<D('.085') and q<D('.100')
        print(S,k,p,q)
