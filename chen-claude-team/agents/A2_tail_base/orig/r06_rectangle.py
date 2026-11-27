"""Scalar certificate for the repaired tail. Uses the standard library only."""

from decimal import Decimal as D, getcontext
from argparse import ArgumentParser

getcontext().prec = 50


def integral(f, a, b):
    n = 1024
    h = (b-a) / n
    interior = sum((4 if i % 2 else 2) * f(a + i*h) for i in range(1, n))
    return (f(a) + f(b) + interior) * h / 3


parser = ArgumentParser(description=__doc__)
parser.add_argument('--endpoint', type=int, choices=(30000, 31000), default=31000)
endpoint = parser.parse_args().endpoint
L = D(endpoint)
eg = D('0.577215664901532861').exp()
epsilon = D(1) / 41219
delta = D('1e-8')
ell = (1+delta).ln()
U = D('.74')
t = D('.496')
ts, eta = ((D('.49475'), D('.000392')) if endpoint == 30000
           else (D('.4949'), D('.00058')))
s = 8*t
lo, hi = D(1)/8, D(1)/3
k = 8*(t-hi)
v = D('1e-10')
f = 2*eg*(s-1).ln()/s
F = 2*eg*(1+integral(lambda x: (x-2).ln()/(x-1), D(3), s))/s
corr = 3*(2-s).exp()/s
m0 = 8*(1-v)*((1+eta)*(f-108*epsilon*corr)-2*eta*(F+106*epsilon*corr))
b = t-D('.25')
jh = integral(lambda x: (2-8*(t-x)).exp()/x, lo, b)+(hi/b).ln()
alpha = D('.5')-t
weighted = eg/(4*t)*(6*(3-8*alpha)/(3-18*alpha)).ln()
m1 = (4*(1+eta)*(1+2/L)*(1+v)/(1-(-L/8).exp())
      * (weighted + 106*epsilon*jh + 2*(2*eg/k+106*epsilon)/L**2))
m2 = ((1+eta)*(1+v)/2 * (2*eg/ts+318*epsilon)*(1+delta)*(1+4/L)
      * (D('.363084')+2/L**2+((hi/lo).ln()+2/L**2)*(6*ell/L+8/L**2)))
ap = D('.279')/(U*L.sqrt())
rectangle = (36*(1+delta).sqrt()/(U*ell*L**4)
             + 13*(1+delta)*L**5*(-L/96).exp()/(U*ell))
levels = (D(87)/16,) if endpoint == 30000 else (D(87)/16, D(11)/2)
for u in levels:
    support_cost = (D(165)/169).ln() + u*D(5000000).ln()
    print('u, ordinary support slack, switch support slack:', u,
          alpha*L-D('3.5')*L.ln()-support_cost,
          (D('.5')-ts)*L-7*L.ln()-support_cost)
print('M0, M1, M2:', m0, m1, m2)
print('AP, corrected rectangle:', ap, rectangle)
print('balance after numerical and finite reserve:', m0-m1-m2-ap-rectangle-D('3e-7')-D('1e-100'))
