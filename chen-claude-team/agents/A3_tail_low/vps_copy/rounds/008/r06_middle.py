"""Switched Selberg error with rectangular bins indexed by the middle prime."""
from decimal import Decimal as D, getcontext

getcontext().prec = 50


def costs(L, t3, a='.093', b='.314', delta='.001', retain_complement=False,
          restore_large_only=False, prime_norm=False, regional_norm=False,
          align_top=False, compact_conductors=False, conductor='.205'):
    L,t,a,b,delta=map(D,(L,t3,a,b,delta))
    assert (L>=500 or (L>=350 and b>=D('.324'))) and D('.093')<=a<=D('.098') and D('.304')<=b<=1/D(3) and D('.42')<=t<=D('.48') and delta==D('.001')
    ell=(1+delta).ln(); g=D(4)/9; h=t*L; u=D('.74'); c=D(conductor); ln2=D(2).ln()
    assert D('.18')<=c<=D('.205')
    blocks=((b,(1-a)/2,D('.5')),(b,(1-b)/2,D(1)))
    short_sq=D('1.000001')*D('1.01')/b**2
    colour_norms=tuple((short_sq*(width.ln()+2/L**2)).sqrt()/6
                       for width in (b/a,1/(3*b)))
    def series(k, timed_norm=False):
        intervals=tuple((l,r,w*colour_norms[i] if timed_norm and regional_norm else w)
                        for i,(l,r,w) in enumerate(blocks))
        if not k:
            return sum(w*(1+(r-l)*L/ell) for l,r,w in intervals)
        if k<0:
            return sum(w*(k*l*L).exp() for l,r,w in intervals)/(1-(k*ell).exp())
        return sum(w*(k*(r*L+ell)).exp() for l,r,w in intervals)/(1-(-k*ell).exp())
    def outer_sum(x):
        return D('2.05')*(1+3*x/2+3*x**2/8+x**3/48)
    outer=outer_sum(h)
    high_outer=outer_sum(h-c*L) if compact_conductors else outer
    low_outer=outer*(1+c*L)**2
    if compact_conductors:
        split=D(256)
        v0=c*L; vb=v0-split.ln()
        assert vb>0
        low_outer=outer_sum(h-vb)*(1+v0+v0**2/8)+outer*(1+vb+vb**2/8)/split
    third_outer=min(outer,D(37)) if retain_complement else outer
    if prime_norm:
        third_outer=min(third_outer,D('7.70'))
    assert (3*(1+1/g)/2**(1+g)).exp()<37
    e8=g*(ln2+h)+8; e7=e8-1; r7=g*(ln2+c*L)+7
    scale=(1+delta)*L**2/u; norm=scale*6*delta.sqrt()/L
    ratio=D(2)**(-D(5)/9)*(1+g*ln2/r7)**D('3.5')
    if align_top:
        ratio=D(2)**(-D(5)/9)*(1+g*ln2/(r7-g*ln2))**D('3.5')
    restored=2*h/(a*L if restore_large_only else ln2)
    if regional_norm:
        restored=min(restored,D('15.1')/((1-(-a*L).exp())*a*L))
    full_restore=outer*restored*(-a*L).exp()
    if compact_conductors:
        def repeated_prime(k):
            if k>t:
                return 0
            return D('7.54')*outer_sum(h-k*L)*(-k*L).exp()/((1-(-k*L).exp())*k*L)
        full_restore=repeated_prime(a)*D('1.256')*7*delta/(a*L**2)+repeated_prime(b)
    return (
        norm*series(0,True)*24*D('2.05')*e8**4/D(40320).sqrt()*((t-D('.5'))*L).exp(),
        norm*series(D('-.5'),True)*6*(e8+g*ln2)**5*high_outer/(5*g*ln2*D(40320).sqrt()),
        norm*series(D('.5'),True)*6*D(2)**g*e7**D('3.5')*third_outer*((g*t-D('.5'))*L).exp()/(D(5040).sqrt()*(1-D(2)**(-g))),
        norm*series(0,True)*3*D(2)**g*high_outer*r7**D('3.5')*(-5*c*L/9).exp()/(D(5040).sqrt()*(1-ratio))*(2 if align_top else 1),
        scale*series(D('-.25'))*L**2*low_outer*((c-D('.25'))*L).exp()*(D('.081')/(a*L) if prime_norm else 1),
        scale*series(0)*full_restore,
    )


if __name__=='__main__':
    for L,t,cap in ((800,'.445','.000239'),(1000,'.445','.0000000146'),(1000,'.460','.054081'),(1700,'.465','.00000000434')):
        terms=costs(L,t); print(L,t,*map(lambda x:format(x,'.5g'),terms),'total',sum(terms))
        assert sum(terms)<D(cap)
