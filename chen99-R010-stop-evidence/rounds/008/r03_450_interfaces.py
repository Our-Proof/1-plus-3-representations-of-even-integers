"""Check endpoint constants for the hard character intervals and finite remainders."""
from decimal import Decimal as D, getcontext
from fractions import Fraction
getcontext().prec = 55
pi = D('3.14159')
a, b0, delta = D('.093'), D('.324'), D('.001')
c, t3, ts = D('.205'), D('.440'), D('.4876')


def character_product(L, b):
    root_error = (2/L+D('2.17'))*(-b*L/2).exp()
    def end(exponent):
        return 2*(exponent/(8*pi)+c/(2*pi)+D('10.3')/L)+root_error
    short, long = end(D('.454')), end(1-a-b)
    return short, long, D('2.512')*short*long


def harmonic(h):
    return D('2.05')*(1+3*h/2+3*h*h/8+h**3/48)


def restore_ratio(L, b):
    x, y, h = a*L, b*L, t3*L
    def marked(r):
        return D('4.537')*harmonic(h-r)*(-r).exp()/r if r<=h else D(0)
    raw = D('1.256')*7*delta*marked(x)/(x*L)+marked(y)
    old = 2*harmonic(h)*h*(-x).exp()/x
    return raw/old


L = D(450)
x = a*L
z = x.exp()
single = (3*x+6)*(-x/2).exp()/(8*pi)
two = (4*x+6)*(-x/2).exp()/(8*pi)
product_log = single+(6+1/a)/(z-2)
bt = 2*L/(b0*L+delta.ln())+2*L/(delta*(b0*L).exp())
radius = (ts-D('.325'))*L/2
gain = D('.57721566')+D(2).ln()-17/(D('.757')*(D('23.05')/3).exp())
weak_mean = D('2485.7262')*(-radius/3).exp()
short, long, prod = character_product(L,b0)
raw_square = L**2/D('.74')*(2*(-x).exp()+2*((D(1)/3-1)*L).exp()+(-L/2).exp()+(-L).exp())
H32 = sum(Fraction(1,j) for j in range(1,33))
assert H32 < Fraction(406,100)
assert prod < D('.05823') and character_product(D(285), D('.304'))[2] < D('.081')
assert product_log.exp()-1 < D('4.4e-9') and two < D('5.7e-9') and bt < 7
assert gain>D('1.26') and weak_mean <D('.01258') and raw_square<D('3.66e-13')
assert character_product(L,D('.325'))[2]<D('.0582')
ratio=restore_ratio(L,D('.325'))
assert ratio < D('3e-9')
for key,val in [('Lee short',short),('Lee long',long),('Lee product',prod),
                ('relative sieve product',product_log.exp()-1),('harmonic two-end',two),
                ('BT short column',bt),('minimal radius sample',radius),('relative numerator',weak_mean),
                ('gain at logR=23.05',gain),('unit, square and prime powers',raw_square),
                ('marked restoration relative to old raw sixth',ratio)]:
    print(key,format(val,'.11g'))
