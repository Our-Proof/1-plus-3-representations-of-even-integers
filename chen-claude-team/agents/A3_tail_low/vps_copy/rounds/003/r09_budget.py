"""Outward decimal intervals for the GRH scalar budget, without prime enumeration."""
from decimal import Decimal as D, getcontext
from math import factorial

getcontext().prec = 50


class I:
    def __init__(self, x, upper=None):
        if isinstance(x, I):
            self.lo, self.hi = x.lo, x.hi
        else:
            self.lo = D(x)
            self.hi = self.lo if upper is None else D(upper)

    def __add__(self, other):
        other = I(other)
        return I((self.lo + other.lo).next_minus(), (self.hi + other.hi).next_plus())

    __radd__ = __add__

    def __neg__(self):
        return I(self.hi.copy_negate(), self.lo.copy_negate())

    def __sub__(self, other):
        return self + (-I(other))

    def __rsub__(self, other):
        return I(other) - self

    def __mul__(self, other):
        other = I(other)
        products = [x*y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return I(min(products).next_minus(), max(products).next_plus())

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = I(other)
        if other.lo <= 0 <= other.hi:
            raise ValueError("Division by interval containing zero")
        return self * I((1 / other.hi).next_minus(), (1 / other.lo).next_plus())

    def __rtruediv__(self, other):
        return I(other) / self

    def ln(self):
        return I(self.lo.ln().next_minus(), self.hi.ln().next_plus())

    def exp(self):
        return I(self.lo.exp().next_minus(), self.hi.exp().next_plus())

    def __pow__(self, n):
        result = I(1)
        for _ in range(n):
            result = result*self
        return result


def lt(a, b):
    if I(a).hi >= I(b).lo:
        raise ValueError(f"Failed comparison: {I(a).hi} < {I(b).lo}")


L, T, a, b = I(100000), I(10**11), I(7).ln(), I(10**11).ln()
w, eg = I('0.12'), I('1.781072', '1.781073')
epsilon, eta = 1/I(50000), 1/I(35000)
theta_error = (4*b+6)/(8*I('3.14')*(b/2).exp()) + 2/(T-2)
lt(theta_error.exp(), 1+epsilon)
series = (b/a).ln() + sum(w**j*(b**j-a**j)/(j*factorial(j)) for j in range(1, 33))
lt(w*b, I('3.1'))
lt(I('3.1')**33/(33*factorial(33))/(1-I('3.1')/34), I('1e-18'))
A = I(7)/6*I('1.25506')*((w*b).exp()/b+(1-w)*(series+I('1e-18')))
V = I(7)/5*I('1.25506')*(1/b+(b/a).ln())
lt(A, I('15.164'))
lt(V, I('4.579'))
lt((-10*w*b+A+V).exp(), eta)
alpha = I('.004')
lt(I('1.24'), alpha*L-8*L.ln()-12*b-I(15).ln())
t = I('.5')-alpha
s, k = 8*t, 8*(t-1/I(3))
delta, v = I('1e-8'), I('1e-10')
ell, J = (1+delta).ln(), (I(8)/3).ln()
h = 3*(2-s).exp()/s
f = 2*eg*(s-1).ln()/s
F = 2*eg/s*(1+(s-3)*(s-2).ln()/2)
m0 = 8*(1-v)*(f-108*epsilon*h-eta*(F+106*epsilon*h))
fstar = 2*eg/k+106*epsilon
iq = eg/(4*t)*(6*(3-8*alpha)/(3-18*alpha)).ln()
m1 = 4*(1+eta)*(1+2/L)*(1+v)/(1-(-L/8).exp())*(iq+106*epsilon*J+2*fstar/L**2)
left, right = 1/I(8), 1/I(3)
step = (right-left)/2048
upper_c = I(0)
for j in range(2048):
    x = left + j*step
    upper_c += step * (2-3*x).ln()/(x*(1-x))
lt(upper_c, I('.364'))
m2 = ((1+eta)*(1+v)/2*(2*eg/t+318*epsilon)*(1+delta)*(1+4/L)
      *(I('.364')+2/L**2+(J+2/L**2)*(6*ell/L+8/L**2)))
U = I('.74')
rect = 36*(1+delta)/(U*ell*L**5)+20*(1+delta)*L**5*(-L/96).exp()/(U*ell)
ap = I('.3')/(U*L**5)
tail = 100*L**5*(-L/8).exp()
lt(I('7.8108'), m0)
lt(m1, I('6.4914'))
lt(m2, I('1.3084'))
lt(rect + ap + tail, I('1e-12'))
lt(I('.011'), m0-m1-m2-rect-ap-tail)
for key, result in [('M0 lower', m0), ('M1 upper', m1), ('M2 upper', m2),
                    ('rectangle upper', rect), ('surplus lower', m0-m1-m2-rect-ap-tail)]:
    print(key, result.lo, result.hi)
