"""Upper Darboux sums for a fixed explicit Chen-sieve certificate."""
from decimal import Decimal as D, getcontext

getcontext().prec = 50
one = D(1)
L = D(7000)
a = D('0.098')
b = one / 3
alpha = D('0.0165')
alpha3 = D('0.0197')
t = D('.5') - alpha
t3 = D('.5') - alpha3
eta, eps = D('0.000392'), one / 41219
v, delta, U = D('1e-10'), D('.0001'), D('.74')
h = (one + delta).ln()
# Broad inequalities around Euler's constant, used in the required directions.
eg_low, eg_up = D('1.78107241'), D('1.78107243')
small = D('1e-15')


def linear_upper(s):
    if s <= 3:
        return 2 * eg_up / s + small
    step = (s - 3) / 64
    terms = []
    for j in range(1, 65):
        x = 2 + j * step
        terms.append((x - 1).ln() / x)
    return 2 * eg_up / s * (1 + step * sum(terms)) + small


s = t / a
k = (t - b) / a
f_lower = 2 * eg_low * (s - 1).ln() / s - small
corr = 3 * (2 - s).exp() / s
m0 = (1-v)/a * ((1+eta)*(f_lower - 108*eps*corr)
                 - 2*eta*(linear_upper(s) + 106*eps*corr)) - small
width = (b-a)/2048
medium_integral = D(0)
triple_integral = D(0)
for j in range(2048):
    left = a + width*j
    right = left + width
    medium_integral += linear_upper((t-right)/a) * (right/left).ln()
    triple_integral += width * ((1-left-b)/b).ln()/(left*(1-left))
medium_integral += small
triple_integral += small
J = (b/a).ln()
fstar = linear_upper(k) + 106*eps
m1 = ((1+eta)*(1+2/L)*(1+v)/(2*a*(1-(-a*L).exp()))
      * (medium_integral + J*106*eps + 2*fstar/L**2)) + small
m2 = ((1+eta)*(1+v)/2*(2*eg_up/t3+106*eps/b)*(1+delta)*(1+4/L)
      * (triple_integral+2/L**2+(J+2/L**2)*(6*h/L+8/L**2))) + small
rect = (36*(1+delta).sqrt() / (U*h*L**3)
        +13*(1+delta)*L**5*(-a*L/6).exp()/(U*h)) + small
ap = D('1.5')*D('.19')/(U*L.sqrt()) + small
support = (D(165)/169).ln() + D(87)/16*D(5000000).ln()
for name, number in [('lower coefficient',m0),('medium half',m1),
                     ('triple half',m2),('AP main',ap),('rectangle',rect),
                     ('support 1',alpha*L-D('3.5')*L.ln()-support),
                     ('support 3',alpha3*L-6*L.ln()-support)]:
    print(name, number)
margin = m0 - m1 - m2 - ap - rect - D('1e-100')
print('remaining',margin)
assert m0>D('10.08526') and m1<D('8.1930') and m2<D('1.87023')
assert ap<D('.004604') and rect<D('.00000142') and margin>D('.0174')
