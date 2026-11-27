"""Six terms of the weighted rectangular discrepancy with the odd outer convolution."""
from decimal import Decimal as D, getcontext
from fractions import Fraction
from math import isqrt, prod

getcontext().prec=48
endpoint_prime=1000
primes=[p for p in range(3, endpoint_prime+1, 2)
        if all(p%k for k in range(2,isqrt(p)+1))]
euler=prod(1+Fraction(3,p*(p-1)) for p in primes)
# Sum over all integers beyond the last cutoff and bound exp(x) by 1/(1-x).
assert euler*Fraction(1000,997) < Fraction(205,100)

def costs(L, c=D(".0657")):
    L=D(L)
    U,a,b,delta=D(".74"),D(".093"),D(".304"),D(".001")
    ell=(1+delta).ln()
    h=L/2-8*L.ln()
    top=1+D(2).ln()+h
    bot=1+D(2).ln()+c*L
    outer=D("2.05")*(1+3*h/2+3*h*h/8+h**3/48)
    count=(1+delta)*L**2/U*(((b-a)/2+1/D(3)-b)*L/ell+D("1.5"))
    norm=count*10*delta.sqrt()/L
    growth=D(2)**(-D(5)/9)*(1+D(2).ln()/bot)**D("3.5")
    return (
        norm*24*D("2.05")*top**4/L**8,
        norm*6*(top+D(2).ln())**5/(5*D(2).ln())*outer*(-a*L/2).exp(),
        norm*6*D(2)**(D(4)/9)*top**D("3.5")*outer*(-L/9).exp()
        /(1-D(2)**(-D(4)/9))/L**(D(32)/9),
        norm*3*D(2)**(D(4)/9)*outer*bot**D("3.5")*(-5*c*L/9).exp()/(1-growth),
        count*120*delta*outer*(1+c*L)**2*((2*c-1/D(6))*L).exp(),
        count*2*outer*h/D(2).ln()*(-a*L).exp(),
    )

if __name__=='__main__':
    for l, cap in [(1600,'.0300'),(1650,'.00602'),(1700,'.00126'),
                   (1750,'.000290'),(1800,'.000093'),(1900,'.000041'),(2000,'.000036')]:
        terms=costs(l)
        print(l, *[format(z,'.6g') for z in terms], 'total',sum(terms))
        assert sum(terms)+D('1e-16')<D(cap)

def factorial_costs(L, beta=8):
    """Use all odd-harmonic convolutions and sum geometric endpoint powers."""
    L=D(L)
    a,b,delta,c,U=map(D,(".093",".304",".001",".0655",".74"))
    regions=((a,b,D(".5")),(b,1/D(3),D(1)))
    ell=(1+delta).ln()
    beta=D(beta)
    h=L/2-beta*L.ln()
    d=D(4)/9
    top=1+D(2).ln()+h
    t8=d*(top-1)+8
    t7=t8-1
    b7=d*(D(2).ln()+c*L)+7
    outer=D("2.05")*(1+3*h/2+3*h**2/8+h**3/48)
    outer_low=(2+c*L/2)**2/2
    def series(k):
        if not k:
            return sum(w*(1+(r-l)*L/ell) for l,r,w in regions)
        ratio=(k*ell).exp()
        # Number of blocks is at most one above the real-valued log length.
        # For either sign of k the following quotient increases with that count.
        return sum(w*(ratio*(k*r*L).exp()-(k*l*L).exp()) for l,r,w in regions)/(ratio-1)
    scale=(1+delta)*L**2/U
    norm=scale*10*delta.sqrt()/L
    tail_ratio=2**(-D(5)/9)*(1+d*D(2).ln()/b7)**D("3.5")
    return (
        norm*series(D(0))*24*D("2.05")*t8**4/(D(40320).sqrt()*L**beta),
        norm*series(D("-.5"))*6*(t8+d*D(2).ln())**5*outer/(5*d*D(2).ln()*D(40320).sqrt()),
        norm*series(D(".5"))*6*2**d*t7**D("3.5")*outer*((D(2)/9-D(".5"))*L).exp()/
        (D(5040).sqrt()*(1-2**(-d))*L**(4*beta/9)),
        norm*series(D(0))*3*2**d*outer*b7**D("3.5")*(-5*c*L/9).exp()/
        (D(5040).sqrt()*(1-tail_ratio)),
        scale*series(D(".25"))*120*delta*outer*outer_low*((2*c-D(".25"))*L).exp(),
        scale*series(D(-1))*2*outer*h/D(2).ln(),
    )

if __name__=='__main__':
    for l, cap in [(1350,'.0821'),(1400,'.01786'),(1450,'.00386'),
                   (1500,'.000823'),(1600,'.0000367')]:
        terms=factorial_costs(l)
        print('factorial',l,*[format(z,'.6g') for z in terms],'total',sum(terms))
        assert sum(terms)+D('1e-16')<D(cap)
