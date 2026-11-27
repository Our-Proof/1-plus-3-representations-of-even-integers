"""Check the 3600 ray, including both complementary triple ranges."""
from decimal import Decimal as D, getcontext, ROUND_CEILING
from argparse import ArgumentParser


getcontext().prec = 48
p=ArgumentParser()
p.add_argument("--endpoint",type=int,choices=(3000,3600),default=3600)
L=D(p.parse_args().endpoint)
A=D(".093")
B=D(".304")
t1,t,t3=[D(".5")-D(a) for a in ((".0321",".0213",".0284") if L==3000 else (".0267",".0210",".0271"))]
delta=D(".001" if L==3000 else ".003")
ell = (1 + delta).ln()
eps = D(".000047127")
eg_hi = D("1.781073")
eg_lo = D("1.781072")
ep0,em0,e1,e2=[D(x)/2**58 for x in (33467983575835,33133577174148,1451170582902130,538539782748017)]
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
s0 = t1/A
step=(s0-4)/ngrid
cor=0
for j in range(ngrid):
    wl=4+j*step
    wr=wl+step
    il=ilow[int((wl-4)*ngrid)]
    cor+=step*il/(wr-1)

h0 = 3 * (2 - s0).exp() / s0
f_lo = 2 * eg_lo * ((s0 - 1).ln()+cor) / s0
zero = (1-v)/A * ((1+ep0)*(f_lo-108*eps*h0) - (ep0+em0)*(2*eg_hi/3+106*eps*h0))

width = (B - A) / ngrid
I = D(0)
cbar = D(0)
for i in range(ngrid):
    lo, hi = A + i * width, A + (i+1)*width
    # F((t-x)/a) increases on this range; 1/x and the cbar kernel decrease.
    I += width * (F_upper((t-hi)/A) + 106*eps*min(D(1),(2-(t-hi)/A).exp())) / lo
    cbar += width * (2-3*lo).ln() / (lo * (1-lo))
wf = F_upper((t-B)/A) + 106*eps
one = (1+e1)*(1+2/L)*(1+v)/(1-D("1e-15"))/(2*A)*(I + 2*wf/L**2)
def triples(left, right, diagonal):
    width=(right-left)/ngrid
    C=0
    for j in range(ngrid):
        x=left+j*width
        v0=x if diagonal else B
        C+=width*((1-x-v0)/v0).ln()/(x*(1-x))
    return (1+e2)*(1+v)*(2*eg_hi/t3+106*eps/B)*(1+delta)*(1+4/L)*(
        C+2/L**2+((right/left).ln()+2/L**2)*(24*ell/L+8/L**2))
two=triples(A,B,False)/2
three=triples(B,1/D(3),True)
ap=D(".195")/U*(L**D("-.5")+L**D("-.4")/2)
rect=3*(36*(1+delta).sqrt()*L**D("-2.4")/(U*ell)+13*(1+delta)*L**5*(-A*L/6).exp()/(U*ell))
if L==3000:
    acc=D(64207011588780900912692)
    ap=D(".195")/U*(L**D("-.6")+D(".082")*acc/(2*D(1500000))*L**3*((t-D(".5"))*L).exp())
    rect=D(".000107")
print(zero,one,two,three,ap,rect,zero-one-two-three-ap-rect)
