"""Independent split-sieve check with the Selberg L1 identity at 1900."""
from decimal import Decimal as D, getcontext, ROUND_CEILING
from argparse import ArgumentParser


getcontext().prec = 48
parser=ArgumentParser()
parser.add_argument("--endpoint",type=int,choices=(1800,1900),default=1900)
L=D(parser.parse_args().endpoint)
low_count=1+1/D(1900)-D("1e-10") if L==1800 else D(1)
high_count=1+1/L+4/L**2 if L==1800 else 1+2/L
gain=D("1.26")/1900 if L==1800 else D(0)
A,B,C=map(D,(".093",".314",".212"))
beta=[D(x) for x in ("3.82","1.85","2.09","8")]
T=D(1500000)
def depth(k,beta):
    cost=(D(".12").ln()+(D(k)/16-1)*T.ln()) if k else D(0)
    return D(".5")-(cost+beta*L.ln()+D(".04"))/L
t1,t2,ts,t3=[depth(k,be) for k,be in zip((94,72,0,0),beta)]
t=t2
delta=D(".001")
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
zero = low_count*(1-v)/A * ((1+ep0)*(f_lo-108*eps*h0) - (ep0+em0)*(2*eg_hi/3+106*eps*h0))

def sel(x):
    w=(ts-x)/2
    finite=(max(D(0),(ts-C)/2-A)+5/L)/(A*L)**2
    excess=(w+5/L)*(w/A).ln()-(w-A) if w>A else D(0)
    return eg_hi/(w+gain-(1+D("1e-12"))*(excess+finite))
I=J=D(0)
for j in range(ngrid):
    dx=(C-A)/ngrid
    l=A+j*dx
    ss=(t2-l-dx)/A
    hf= min(D(1),(2-ss).exp())
    I+=dx/l*(F_upper(ss)+106*eps*hf)
    dx=(B-C)/ngrid
    l=C+j*dx
    J+=dx/l*sel(l+dx)
one=high_count/(2*(1-D("1e-15")))*(
    (1+e1)*(1+v)/A*(I+2*(F_upper((t2-C)/A)+106*eps)/L**2)
    +J+2*sel(B)/L**2)
def triples(left, right, diagonal):
    width=(right-left)/ngrid
    C=0
    for j in range(ngrid):
        x=left+j*width
        v0=x if diagonal else B
        C+=width*((1-x-v0)/v0).ln()/(x*(1-x))
    return (2*eg_hi/(t3+2*gain))*(1+delta)*(1+4/L)*(
        C+2/L**2+((right/left).ln()+2/L**2)*(24*ell/L+8/L**2))
two=triples(A,B,False)/2
three=triples(B,1/D(3),True)
acc=D(42903300784599412480693)
base=D(".195")/U*(L**(3-beta[0])+D(".041" if L==1800 else ".082")*acc/(2*D(1500000))*L**3*((t2-D(".5"))*L).exp())
near=D(".195")*D("2.17")**2*D(".47")/(2*U**3*D(".087")**2)*L*((ts-D(".5"))*L).exp()*((B/C).ln()+2/L**2)
rect=D(".005173" if L==1800 else ".004254")
print(zero,one,two,three,base,near,rect,zero-one-two-three-base-near-rect)
