"""Two-region bound for the trapezoid-weighted sieve at 1750."""
from decimal import Decimal as D, getcontext, ROUND_CEILING
from argparse import ArgumentParser


getcontext().prec = 48
parser = ArgumentParser()
parser.add_argument("endpoint", type=int, nargs="?", default=1750)
parser.add_argument("--switch-beta", default="8")
parser.add_argument("--plain", action="store_true")
parser.add_argument("--middle-depth", type=D)
parser.add_argument("--smooth", type=int, choices=(0,100,1000), default=1000)
parser.add_argument("--ceiling", type=int, default=1900)
parser.add_argument("--g2",type=D,choices=(D("1.60"),D(2),D(5)),default=D(5))
parser.add_argument("--tuned",action="store_true")
parser.add_argument("--adaptive", type=D, help="combined finite and AP cost for ordinary branches")
parser.add_argument("--mean",action="store_true")
parser.add_argument("--nohead",action="store_true")
parser.add_argument("--ts",type=D,default=D(".489"))
parser.add_argument("--grid",type=int,default=4096)
parser.add_argument("--t2",type=D,default=D(".474"))
parser.add_argument("--twocolour",action="store_true")
parser.add_argument("--deepshell",action="store_true")
parser.add_argument("--log-weight",action="store_true")
parser.add_argument("--trim",action="store_true")
parser.add_argument("--b",type=D,default=D(".314"))
parser.add_argument("--c",type=D,default=D(".22"))
parser.add_argument("--a",type=D,default=D(".093"))
parser.add_argument("--t1",type=D,default=D(".474"))
parser.add_argument("--full-small-cost",type=D)
parser.add_argument("--short-norm",action="store_true")
parser.add_argument("--gcd-mass",action="store_true")
parser.add_argument("--cancel-small",action="store_true")
parser.add_argument("--top-abel",action="store_true")
parser.add_argument("--vary-mean-radius",action="store_true")
parser.add_argument("--cancel-three-ap",action="store_true")
args=parser.parse_args()
L=D(args.endpoint)
assert 450<=L<=1800
if L<500:
    assert args.smooth==0 and args.ceiling<=500 and args.b>=D(".324") and args.deepshell
shape=D(args.smooth+1)/(args.smooth+2)
ap_constant={1000:D("1.675"),100:D("1.313"),0:D(".269")}[args.smooth]
low_count=shape-D("1e-12")
high_count=shape
gain=D("1.26")/args.ceiling
assert L<=args.ceiling
A,B,C=map(D,(".093",".314",".212"))
beta=[D(x) for x in ("3.10","1.14","1.38",args.switch_beta)]
if args.tuned:
    B,C=D(".322"),D(".183") if args.g2==D("1.60") else D(".190")
    beta[1:3]=[D(".90"),D("1.40")]
    wmin=D(".085")
    if args.mean: beta[2]=D("1.15")
    if args.mean and L<1300: beta[0]=D("1.05")
else:
    wmin=D(".087")
T=D(1500000)
def depth(k,beta):
    cost=(D(".12").ln()+(D(k)/16-1)*T.ln()) if k else D(0)
    return D(".5")-(cost+beta*L.ln()+D(".04"))/L
t1,t2,ts,t3=[depth(k,be) for k,be in zip((94,72,0,0),beta)]
if args.middle_depth is not None:
    t3=args.middle_depth
if args.adaptive is not None:
    assert D(".093")<=args.a<=D(".098")
    A=args.a
    t1=args.t1
    t2=args.t2
    ts=args.ts
    C=args.c
    B=args.b
    wmin=D(".07") if args.vary_mean_radius else (D(".08") if args.mean else D(".087"))
t=t2
delta=D(".001")
ell = (1 + delta).ln()
eps = D(".000047127")
eg_hi = D("1.781073")
eg_lo = D("1.781072")
ep0,em0,e1,e2=[D(x)/2**58 for x in (33467983575835,33133577174148,1451170582902130,538539782748017)]
v = D("1e-7") if L<500 else (D("1e-8") if L<800 else D("1e-10"))
U = D(".74")
ngrid = args.grid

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

if args.adaptive is not None:
    zero=low_count*(1-v)/A * (f_lo-108*eps*h0)
    e1=D(0)

def sel(x):
    w=(ts-x)/2
    finite=(max(D(0),(ts-C)/2-A)+args.g2/L)/(A*L)**2
    excess=(w+args.g2/L)*(w/A).ln()-(w-A) if w>A else D(0)
    return eg_hi/(w+gain-(1+D("1e-12"))*(excess+finite))
I=J=J2=D(0)
for j in range(ngrid):
    dx=(C-A)/ngrid
    l=A+j*dx
    ss=(t2-l-dx)/A
    hf= min(D(1),(2-ss).exp())
    I+=dx/l*(F_upper(ss)+106*eps*hf)
    dx=(B-C)/ngrid
    l=C+j*dx
    J+=dx/l*sel(l+dx)
    J2+=dx/l*(sel(l+dx)/eg_hi)**2
one=high_count/(2*(1-D("1e-15")))*(
    (1+e1)*(1+v)/A*(I+2*(F_upper((t2-C)/A)+106*eps)/L**2)
    +J+2*sel(B)/L**2)
if args.full_small_cost is not None:
    assert args.adaptive is not None
    one=high_count/(2*(1-D("1e-15")))*(J+2*sel(B)/L**2)+args.full_small_cost
def triples(left, right, diagonal):
    width=(right-left)/ngrid
    C=0
    for j in range(ngrid):
        x=left+j*width
        v0=x if diagonal else B
        C+=width*((1-x-v0)/v0).ln()/(x*(1-x))
    prime_factor=1+4/L if args.plain else shape+4/L+delta/((1+delta)*(args.smooth+2))+D("1e-12")
    if not args.smooth:
        prime_factor=(1+delta)/(2*(1-2*(-L).exp()))*(1+D(".152" if args.log_weight else "1.59")/L)
    return (2*eg_hi/(t3+2*gain))*(1+delta)*prime_factor*(
        C+2/L**2+((right/left).ln()+2/L**2)*(24*ell/L+8/L**2))
two=triples(A,B,False)/2
three=triples(B,1/D(3),True)
if args.trim:
    assert not args.smooth and args.log_weight and (1-3*B)*L/2>D(8).ln()
    step=(B-A)/16
    lower=0
    for i in range(16):
        u=A+i*step
        lower+=4/(1-u)**2*(((u+step)/u).ln()-2/L**2)
    two-=eg_lo/(t3+2*gain)/args.ceiling*lower*D(".99")*D(".499")*D(".249")/(1+delta)**3
acc=D(42903300784599412480693)
base=(ap_constant/L)/U*(L**(3-beta[0])+D(".041")*acc/(2*D(1500000))*L**3*((t2-D(".5"))*L).exp())
loc,aconst=(D(".45"),D(".757")) if args.g2==D("1.60") else (D(".47"),U)
if args.tuned and args.mean and L<1300:
    base=ap_constant*D(".041")*L**2/(U*T)*(D(705826855601605591342216499143)*((t1-D(".5"))*L).exp()+acc/2*((t2-D(".5"))*L).exp())
near=ap_constant/L*D("2.17")**2*loc/(2*U*aconst**2*wmin**2)*L*((ts-D(".5"))*L).exp()*((B/C).ln()+2/L**2)
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "006"))
from r10_selberg_cost import factorial_costs
if args.mean:
    if args.vary_mean_radius:
        assert L>=450 and args.ceiling<=500 and (ts-B)*L/2>=34
        mean_factor=1+D(2486)*(-(ts-B)*L/6).exp()
    else:
        assert ts-B>=D(".16")
        mean_factor=D("1.01528") if L<500 else (D("1.00458") if L<1000 else D("1.003"))
    ap_factor=mean_factor**2
    if args.cancel_three_ap:
        assert args.ceiling<=500
        error3=D(2486)*D(3)**(D(1)/3)*(-(ts-B)*L/6).exp()
        ap_factor=max(ap_factor/2,ap_factor-D(2)/9*max(D(0),1-error3)**2)
    near=ap_constant*ap_factor/(2*U)*((ts-D(".5"))*L).exp()*(J2+2*(sel(B)/eg_hi)**2/L**2)
if args.adaptive is not None:
    assert 450<=L<=1450 and args.ceiling<=1450
    base=args.adaptive
    # The 90-bin exact odd primorial bound is <.00875 on this full band.
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "008"))
    from r06_middle import costs as middle_costs
    parts=list(middle_costs(L,t3,b=B,retain_complement=args.twocolour))
    if args.nohead: head=D(1)
    elif not args.mean: 
        assert L>=1000 and t3==D(".462")
        head=D(".00876")
    else:
        from r06_xi import head as shell_bound
        head=shell_bound(L,t3,D("1.60"),args.twocolour)
        assert (1+t3)/(998*D(1000).ln())-D(2)/args.ceiling<0
    if args.deepshell:
        assert args.twocolour and args.mean and not args.nohead
        from r10_shell import head as deep_head
        head=deep_head(L,t3,args.ceiling,args.gcd_mass,args.cancel_small,args.top_abel)
        if args.top_abel:
            g=D(4)/9; log2=D(2).ln()
            low=7+g*D(".205")*L
            ratio=lambda r:D(2)**(-D(5)/9)*(1+g*log2/r)**D("3.5")
            assert D(2)**(D(5)/9)*(1-ratio(low+g*log2))/(1-ratio(low))<2
            head*=D(".375")
            parts[3]*=2
        parts[2]*=D("7.70")/37
        parts[4]*=D(".081")/(A*L)
        parts[5]*=D(8)/(A*L*t3*L)
        if args.short_norm:
            assert L>=450 and D(".324")<=B<=D(".33")
            assert (D("1.000001")*D("1.01")*((D(".33")/A).ln()+2/L**2)).sqrt()/D(".324")<D("3.54")
            for i in range(4):
                parts[i]*=D(".59")
    rect=head*parts[0]+sum(parts[1:])
elif args.middle_depth is None:
    rect=sum(factorial_costs(L,beta[3]))
else:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "008"))
    from r06_middle import costs as middle_costs
    rect=sum(middle_costs(L,t3,b=B))
assert ((ts-B)/2)*L>=(34 if args.mean else 72)
assert 2**25*(D(9)-36).exp()<D(".01")*D(".01")
assert wmin<eg_hi/sel(B)
print(zero,one,two,three,base,near,rect,zero-one-two-three-base-near-rect-D("1e-6"))
