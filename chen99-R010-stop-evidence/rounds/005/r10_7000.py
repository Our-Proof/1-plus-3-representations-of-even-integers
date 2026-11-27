"""Outward-facing Riemann sums for three proposals at z=N^.098."""
from decimal import Decimal as D, getcontext, ROUND_CEILING
from argparse import ArgumentParser

getcontext().prec = 48
parser = ArgumentParser()
parser.add_argument("--endpoint", type=int, choices=(5000, 6000, 7000), default=7000)
L = D(parser.parse_args().endpoint)
A = D(".0985" if L == 5000 else ".098")
B = 1 / D(3)
t = D(".4836" if L == 5000 else ".4835")
t3 = {5000: D(".47694"), 6000: D(".4798"), 7000: D(".4803")}[L]
delta = D(".0001")
ell = (1 + delta).ln()
eps = 1 / D(41219)
eg_hi = D("1.781073")
eg_lo = D("1.781072")
eta = D(".000392")
v = D("1e-10")
U = D(".74")
ngrid = 8192

# For 3 <= s <= 5 the integrand is positive increasing. Round up s to
# the next mesh point, then bound the integral by endpoint rectangles.
int_F = [D(0)]
for j in range(1, 2 * ngrid + 1):
    x = 3 + D(j) / ngrid
    int_F.append(int_F[-1] + (x - 2).ln() / ((x - 1) * ngrid))

def F_upper(s):
    i = max(0, int(((s - 3) * ngrid).to_integral_value(rounding=ROUND_CEILING)))
    return 2 * eg_hi * (1 + int_F[i]) / s

s0 = t / A
h0 = 3 * (2 - s0).exp() / s0
f_lo = 2 * eg_lo * (s0 - 1).ln() / s0
zero = (1-v)/A * ((1+eta)*(f_lo-108*eps*h0) - 2*eta*(F_upper(s0)+106*eps*h0))

width = (B - A) / ngrid
I = D(0)
cbar = D(0)
for i in range(ngrid):
    lo, hi = A + i * width, A + (i+1)*width
    # F((t-x)/a) increases on this range; 1/x and the cbar kernel decrease.
    I += width * (F_upper((t-hi)/A) + 106*eps) / lo
    cbar += width * (2-3*lo).ln() / (lo * (1-lo))
wf = F_upper((t-B)/A) + 106*eps
one = (1+eta)*(1+2/L)*(1+v)/(1-D("1e-15"))/(2*A)*(I + 2*wf/L**2)
two = (1+eta)*(1+v)/2*(2*eg_hi/t3+318*eps)*(1+delta)*(1+4/L)*(
    cbar + 2/L**2 + ((B/A).ln()+2/L**2)*(6*ell/L+8/L**2))
ap = D("1.5")*D(".190")/(U*L.sqrt())
beta1 = D("1.5" if L == 5000 else "3.5")
beta3 = D("5.5" if L == 5000 else "6")
if L == 5000:
    accepted = D(655257348020585286337311701158)
    ap = (D("1.5") * D(".190") / U * 4 * accepted * D(".037")
          * L**3 * ((t-D(".5"))*L).exp()/D(5000000))
rect = 36*(1+delta).sqrt()*L**(3-beta3)/(U*ell)
rect += 13*(1+delta)*L**5*(-A*L/6).exp()/(U*ell)
medium_exponent = D(87 if L == 7000 else 71) / 16
support = (D(165)/169).ln()+medium_exponent*D(5000000).ln()
print("s thresholds", s0, (t-B)/A, (t-A)/A, 3*t3)
print("m0,m1,m2,cbar",zero, one, two, cbar)
print("ap,rectangle,net",ap,rect,zero-one-two-ap-rect)
print("support slacks", (D(".5")-t)*L-beta1*L.ln()-support,
      (D(".5")-t3)*L-beta3*L.ln()-support)
