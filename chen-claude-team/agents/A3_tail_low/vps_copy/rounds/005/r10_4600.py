"""Check the 4600 ray with a twofold integral for the lower sieve function."""
from decimal import Decimal as D, getcontext, ROUND_CEILING
from argparse import ArgumentParser


getcontext().prec = 48
parser = ArgumentParser()
parser.add_argument("--endpoint", type=int, choices=(3900, 3950, 4600), default=4600)
L=D(parser.parse_args().endpoint)
A={3900: D(".091"), 3950: D(".090"), 4600: D(".089")}[L]
B=1/D(3)
t = D(".5") - {3900: D(".02052"), 3950: D(".02026"), 4600: D(".0214")}[L]
t3 = D(".5") - {3900: D(".02922"), 3950: D(".02887"), 4600: D(".026")}[L]
delta = D(".0001")
ell = (1 + delta).ln()
eps = 1 / D(41219)
eg_hi = D("1.781073")
eg_lo = D("1.781072")
eta = D(".000392")
v = D("1e-10")
U = D(".74")
ngrid = 4096

# For 3 <= s <= 5 the integrand is positive increasing. Round up s to
# the next mesh point, then bound the integral by endpoint rectangles.
int_F = [D(0)]
for j in range(1, 2 * ngrid + 1):
    x = 3 + D(j) / ngrid
    int_F.append(int_F[-1] + (x - 2).ln() / ((x - 1) * ngrid))

def F_upper(s):
    i = max(0, int(((s - 3) * ngrid).to_integral_value(rounding=ROUND_CEILING)))
    return 2 * eg_hi * (1 + int_F[i]) / s

# A lower endpoint mesh for the increasing nonnegative integral I(v).
ilow = [D(0)]
for j in range(2*ngrid):
    left=3+D(j)/ngrid
    ilow.append(ilow[-1]+(left-2).ln()/((left-1)*ngrid))
s0 = t/A
step=(s0-4)/ngrid
cor=0
for j in range(ngrid):
    wl=4+j*step
    wr=wl+step
    il=ilow[int((wl-4)*ngrid)]
    cor+=step*il/(wr-1)

h0 = 3 * (2 - s0).exp() / s0
f_lo = 2 * eg_lo * ((s0 - 1).ln()+cor) / s0
zero = (1-v)/A * ((1+eta)*(f_lo-108*eps*h0) - 2*eta*(2*eg_hi/3+106*eps*h0))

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
ap = D("1.5")*D(".195")/(U*L.sqrt())
beta1 = D("3.5" if L == 4600 else "1.35")
beta3 = D("6" if L == 4600 else "5.5")
if L != 4600:
    accepted = D(655257348020585286337311701158)
    ap = D("1.5")*D(".195")/U*4*accepted*D(".037")/D(5000000)*L**3*((t-D(".5"))*L).exp()
rect = 36*(1+delta).sqrt()*L**(3-beta3)/(U*ell)
rect += 13*(1+delta)*L**5*(-A*L/6).exp()/(U*ell)
medium_exponent = D(71) / 16
support = (D(165)/169).ln()+medium_exponent*D(5000000).ln()
print("s thresholds", s0, (t-B)/A, (t-A)/A, 3*t3)
print("m0,m1,m2,cbar",zero, one, two, cbar)
print("ap,rectangle,net",ap,rect,zero-one-two-ap-rect)
print("support slacks", (D(".5")-t)*L-beta1*L.ln()-support,
      (D(".5")-t3)*L-beta3*L.ln()-support)
