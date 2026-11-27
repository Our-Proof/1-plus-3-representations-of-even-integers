"""Two switched regions, with all Selberg lcm weights charged in absolute value."""
from decimal import Decimal as D, getcontext

getcontext().prec=48
u,a,b,delta,c=D('.74'),D('.093'),D('.304'),D('.001'),D('.065')
ell=(1+delta).ln()


def costs(L):
    L=D(L)
    tau=10*delta.sqrt()/L
    rectangles=((b-a)/2+1/D(3)-b)*L/ell+D('1.5')
    scale=(1+delta)*L**2*rectangles/u
    high=scale*tau
    j=1+D(2).ln()+c*L
    return [high*108*L**(-4),
            high*16*L**8*(-a*L/2).exp(),
            high*22*L**8*(-L/9).exp(),
            high*3*D(2)**(D(4)/9)*(D('.55')*L)**3*j**D('3.5')*(-5*c*L/9).exp()/(1-D(2)**(-D(5)/9+D('3.5')/j)),
            scale*120*delta*(D('.55')*L)**3*(1+c*L)**2*((2*c-1/D(6))*L).exp(),
            scale*D('.25')*L**4*(-a*L).exp()]


if __name__=='__main__':
    for endpoint,maximum in [(1900,'.004254'),(2000,'.001602'),(3000,'.000693')]:
        terms=costs(endpoint)
        print(endpoint,*[format(v,'.8g') for v in terms],'total',sum(terms))
        assert sum(terms)+D('1e-18')<D(maximum)
