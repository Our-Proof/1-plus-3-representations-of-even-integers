"""Independent scalar check at log N=24274. Run with Python's standard library."""

from decimal import Decimal as D, getcontext

getcontext().prec = 55


def simpson(func, left, right, panels=1024):
    step = (right - left) / panels
    weighted = func(left) + func(right)
    for j in range(1, panels):
        weighted += (4 if j % 2 else 2) * func(left + j * step)
    return weighted * step / 3


L = D(24274)
alpha = D(1057) / 250000
beta = D(93) / 50
t = D('0.5') - alpha
s = 8 * t
k = 8 * (t - D(1) / 3)
epsilon = D(1) / 41219
eta_upper, eta_lower = D(1) / 2706, D(1) / 2709
eg = D('0.577215664901532861').exp()
v = D('1e-10')
delta = D('1e-8')
ell = (1 + delta).ln()
one_eighth, one_third = D(1) / 8, D(1) / 3
j = (D(8) / 3).ln()
cut = t - D('0.25')
f = 2 * eg * (s - 1).ln() / s
F = 2 * eg / s * (1 + simpson(lambda x: (x - 2).ln() / (x - 1), D(3), s))
corr = 3 * (2 - s).exp() / s
m0 = 8 * (1-v) * ((1+eta_upper)*(f-108*epsilon*corr)
                    - (eta_upper+eta_lower)*(F+106*epsilon*corr))
fstar = 2*eg/k + 106*epsilon
i = eg/(4*t) * (6*(3-8*alpha)/(3-18*alpha)).ln()
jh = simpson(lambda x: (2-8*(t-x)).exp()/x, one_eighth, cut) + (one_third/cut).ln()
m1 = (4*(1+eta_upper)*(1+2/L)*(1+v)/(1-(-L/8).exp())
      * (i + 106*epsilon*jh + 2*fstar/L**2))
c = simpson(lambda x: (2-3*x).ln()/(x*(1-x)), one_eighth, one_third)
# Use the wider upper bound 0.363084 to allow independent integral rounding.
m2 = ((1+eta_upper)*(1+v)/2*(2*eg/t+318*epsilon)*(1+delta)*(1+4/L)
      * (D('.363084')+2/L**2+(j+2/L**2)*(6*ell/L+8/L**2)))
support_slack = alpha*L-beta*L.ln()-(D(165)/169).ln()-D(87)/16*D(5000000).ln()
leading_ap = D('1.5') * (D('.036412')/992601) * D('.186')/D('.74') * D(24799)**(3-beta)
print('c, M0, M1, M2 =', c, m0, m1, m2)
print('support slack, conservative AP =', support_slack, leading_ap)
print('balance after coarse numerical reserve 3e-7 =', m0-m1-m2-leading_ap-D('3e-7'))
