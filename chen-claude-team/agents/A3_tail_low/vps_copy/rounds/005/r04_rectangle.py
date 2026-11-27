"""Outward monotone quadrature and rectangle verification at r06's proposed endpoint."""
from decimal import Decimal as D, ROUND_CEILING, getcontext

getcontext().prec = 45
L = D(21000)
delta = D('.00005')
h = (1 + delta).ln()
betas = [D('2.01'), D('1.75'), D('3.71')]
alphas = [D('.0042109'), D('.0040877'), D('.0050166')]
eta = D('.000392')
eps = 1 / D(41219)
v = D('1e-10')
U = D('.74')
gl, gu = D('1.78107241798'), D('1.78107241800')
one_third = 1 / D(3)
t1, t2, t3 = (D('.5') - a for a in alphas)
s = 8 * t1
k = 8 * (t2 - one_third)
mid = t2 - D('.25')


def upper_rectangles(f, a, b, count=2048):
    step = (b-a)/count
    return step * sum(f(a+j*step) for j in range(1, count+1))


corr = 3 * (2-s).exp()/s
f = 2*gl*(s-1).ln()/s
F = 2*gu/s * (1+upper_rectangles(lambda x: (x-2).ln()/(x-1), D(3), s))
M0 = 8*(1-v)*((1+eta)*(f-108*eps*corr) - 2*eta*(F+106*eps*corr))
Fstar = 2*gu/k + 106*eps
J = (D(8)/3).ln()
Jh = upper_rectangles(lambda x: (2-8*(t2-x)).exp()/x, D('.125'), mid) + (one_third/mid).ln()
I = gu/(4*t2)*(6*(3-8*alphas[1])/(3-18*alphas[1])).ln()
M1 = 4*(1+eta)*(1+v)*(1+2/L)/(1-(-L/8).exp())*(I+106*eps*Jh+2*Fstar/L**2)
mass = D('.363084')+2/L**2+(J+2/L**2)*(6*h/L+8/L**2)
M2 = (1+eta)*(1+v)/2*(2*gu/t3+318*eps)*(1+delta)*(1+4/L)*mass
c = (D(165)/169).ln() + D(71)/16*D(5000000).ln()
slacks = [a*L-beta*L.ln()-c for a,beta in zip(alphas,betas)]
Jrect = (5*L/(24*h)).to_integral_value(rounding=ROUND_CEILING)
t = D('4.76')*delta.sqrt()/L
rect = D('.209')*D('15.6')*D('4.76')*(delta*(1+delta)).sqrt()/(U*h)*L**(2-betas[2])
tail = 13*(1+delta)*L**5*(-L/96).exp()/(U*h)
print('j, multiplier, rectangle, tail:', Jrect, t, rect, tail)
print('support slacks:', *slacks)
print('outward M0 M1 M2:', M0, M1, M2)
for top in (22000, 25000, 30000):
    end = D(top)
    charge = D('.186')/U*D('.03642')/992601*(end**(3-betas[0])+end**(3-betas[1])/2)
    print('top, AP, budget:', top, charge, M0-M1-M2-charge-rect-tail-D('3e-7')-D('1e-100'))
